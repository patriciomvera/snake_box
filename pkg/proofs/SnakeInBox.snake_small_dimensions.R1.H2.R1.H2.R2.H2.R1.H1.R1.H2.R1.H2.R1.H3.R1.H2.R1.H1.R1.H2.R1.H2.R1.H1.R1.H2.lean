import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(31,true,true),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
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
  (∀ z ∈ ([(49,false,true),(31,false,true),(31,true,true),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(49,false,false),(31,false,true),(31,true,true),(47,true,true),(7,false,false),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (49 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 13087367299) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 110512261111943)) (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)))))) (.fork (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183188128672001376388) (leaf 25840603750407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 118209782145159) (leaf 122713866717087114120544390))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48932092846101) (leaf 84626873552489231146975240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 105014032031887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 100617059360903) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128104984289417))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (leaf 105015105872015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299797))) (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200))) (.fork (.fork (leaf 1531963) (leaf 67623924949019)) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630687883271) (leaf 98531217821735768226848834)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 137221566992414602499211398) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 57730333745221))) (.fork (leaf 57729796874249) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (.fork (leaf 44535523106831) (leaf 61028331806735)) (.fork (leaf 52232104534087) (leaf 61029271330891)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 101553901283135817486237712))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (leaf 51132995625029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327672045651) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (.fork (leaf 141453323896930263275028676) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 65426915254295)))))) (.fork (.fork (.fork (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (leaf 53332287234073))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7181475939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 128108608643239) (leaf 135805726941411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 130307497500845) (.fork (leaf 1957999) (leaf 69826438291503)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110621361578709332567834670) (leaf 110621361578709332567638062)) (.fork (leaf 132507192058063) (leaf 140203907735759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 141303419363561))) (.fork (leaf 132507192074417) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (leaf 66528440148023))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4342037))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4292893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4276567)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (leaf 4227445))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4358517))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4424097)) (.fork (leaf 4489633) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (.fork (leaf 4473273) (leaf 4440509)) (.fork (leaf 4407743) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4440541) (leaf 4407775))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4506085) (leaf 4424177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1138795) (leaf 1925259))) (.fork (.fork (leaf 16107044875) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 9664552976))) (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (leaf 1204315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 16643981331) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (.fork (leaf 136350985551916) (leaf 12550783022)) (.fork (leaf 13087653934) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 14228611156))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1597555) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16107044971) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38924746820) (leaf 39058980934))))) (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39595999320) (leaf 5046837))) (.fork (leaf 42149421623) (.fork (leaf 5227125) (leaf 5309055)))) (.fork (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 5554845))) (.fork (.fork (leaf 5636775) (leaf 46981849669)) (.fork (leaf 47787254343) (leaf 48592659017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6103631))) (.fork (leaf 113) (.fork (leaf 9866141827) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 83022725570691) (.fork (leaf 119691183116071077963448452) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 122109330011296305306026116) (leaf 47832447049751))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 10537361555)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 55528894341157) (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 127004935774343))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 130304812884139) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 66524816023607)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 44535120453701) (leaf 57729796874311))) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 114912455598217) (leaf 128107668906121))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 131405666967751) (leaf 114912858267791)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609439694991) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 119311307415701) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 142662397308512430458470552) (leaf 138003676356763))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 122609976598687)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 146893563953245979992965286) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 68726792429613) (leaf 148707174039094307952623788))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 132507192107241) (leaf 141303419363565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419314385))) (.fork (leaf 138005018599635) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 136905775440087) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 66528440393833) (.fork (leaf 136905775554793) (leaf 17114833147))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 4227429) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4424069) (leaf 4456839))) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4555177) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4456895) (.fork (leaf 4456897) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4456903) (leaf 4538825))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4489677) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4473319) (.fork (leaf 4506087) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456951) (leaf 4424189))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 12080734260) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 1990795) (leaf 16644137080))) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 117659421818926)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 109963377180726) (leaf 117659958689846))) (.fork (leaf 14227767355) (.fork (leaf 14227824724) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 14362042454) (.fork (leaf 16108052592) (leaf 38387613732))) (.fork (leaf 38790381618) (.fork (leaf 44297167421) (leaf 5489301)))) (.fork (.fork (leaf 5571231) (.fork (leaf 46310679107) (leaf 5653161))) (.fork (.fork (leaf 5735091) (leaf 192)) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x838303a081d000e0ff683fb617ec07ed0df682fb00fb70ef606f6817b433d813da01ed87bb03bb40dda1aec0aede02ec1ced0676813b063b411db00760fb683db42ed80edb86db02db406da1d6c0d6d02b6c32d812da016d0f360736f819b069b414da026c1c6d0636c08d830da086d00360fd6e0fac17ad03d686eb02eb4075b0ed606d6816b43358135bc03583d5a0ead03560d5682ab602ac1cad0656812b062b70456005687cb41e582e5a072d86cb02cb4065a1d2c0d2df814b064b4125a012c1e2d0716c0c58345a0a2d01160e16e0c2c042d0c16820b000b43f9b07e60be681f343798179bc07983b9a0dcd02e60ce68273601cc1ecd076681b306b3705660166873341998099a18cd8233003343e9a0f4c174df03a60da682d3406983a9a0d4d815306534129a014c1e4dc1c980c9a1a4d05260126871360c4c044d0c2682130013787e303e342f1a078c1b8d05c6c07183b1a0d8d02c60cc6e098c018d0f4683a301a361a8c0a8d0146872303237f02460c468223401183e1a0f0d81c306c34161a030c1d0dc1a180a1a190d04860086878360e0c060d0d06828300837870303034081a180c080d0006c3fe81fea17f503fa0dfae0bf403f50efa837d017d433eb04fa00fa87bd41de80debe1af40af5017a873d033d409eb0c7a047a803d43ee81eeb85dd01dd436ea0b7403750ebac1ae80aea197504ba00baf0f3a073a819d434e814ea0275871d031d408ea18740875c00e83f6a0fb50bda03dac3768176a03b50eda06dafc0b68336a09b500da0f5a83ad606b41ab5055a80ad072d7065a025a862d41168016a1f3583cd05cd40e6a1b340b35e03341d35069a814d064d4126b009a0f1a838d40c68346b828d008d4386a0c3404350c1ac1068006a1fd507ea0beaf81f506f5417aa03d41dd506eac0ba833aa09d500ea0f6ae0ed406d50d6a82b500b5439ab066a026a8635411a801abc3ea81eaa175503aa0daa82d5603541d5506aa81550655704aa00aa879541ca80cab0d2a052a8095438a818abfc08a830aa0855002a0fca83e56179407950dca82e500e570eca06ca816543328132a019587a503a540d2a1a940a95e02941c95064a812506254112b004a0f8a83c540e28362b82c500c543a2a0d1405150c8ac1228022a1e15070a030af868502854042a1c140c15020ac3028102a00150ff207f2e17e407e50df282f900f943bcb06f202f28679413c803cbc3dc81dca06e50d72057280b961ce40ce5027286390239700720fb283d942ec80eca1b6582d900d943aca0d640565f86590259402ca1e640e650332c34c814ca02650e320632e046418650432801907e941f4b0bd203d286e941748074bc3b481b4a05a50cd204d2806961ea40ea5035286a902a9701520e52832940948314a08a5802907c941e4a07241b25f05920192874941a480a4a19258249004943c4a0e240625c3448144a02250e1206128109618240825001287f103f1785f101f14378a0bc403c50ee2c1b880b8a19c504e200e2e1ec40ec5036286b102b1602c41cc50662813106317f0462006287d141e882e8a074586d102d14068a1d440d45c0a88328a094500a20f228391606441a450522809107117831101114308a084400450fc2c1f082f0a07850dc205c2e03841d8506c2816106614130b00c20f4283a140d08350be0a8402850e42832101214310b0442004287c141e080e0b86c102c14060a1d040d050282c3208120a01050f020702f03020d02828140408380a0c05810106014100a00041ff9c1ff02ff207f90dfc05fcc07f03bf20df902fc0cfcfc13f003f21ef9077c037c86be60af802f90e7c833e013e70c7c047c803e43ef01ef2177981de06de416f203781d79e0d7805790cbc825e005e43cf3073c033c869e414f004f3871e031e408f218780879003cc3f701f7217b903dc0ddcf82ee00ee43b720db805b90cdcc137003721eb9075c035ce1ab80ab9015c872e032e409730c5c045c802e43e701e73c2e700e721b39059c019c874e60d3805390c9c824e004e70f1c071c818e434701473011c0e1c830e408703073fe083800390fec83f605f640fb30dec05ec80f643bb01bb381760676413b201d81ed9076cc0db035b20ad9016c0e6cf066c026c8636411b001b21f5983d605d640eb21b580b59c06b03ab20d5902ac0cac8256601581e59072c819606967c14b004b21c59062c022c86166085800590fcc83e605e6703cc0dcc82e6407303b320d99816606664133201981e99e0e9806990d4c82a600a643933064c024c862641130013387c603c640e321b180b19018cc3a301a3205190c8c048cfc02303c320e19030c0d0c8286602181c19060c810606067040c000c87fa41fd02fd207e986fa02fa407d21de80de9e05e819e904f4807a07ba41dd303740d7482ba405d039d3833a013a431d208e800e90fb4c1ed02ed207690db405b4f80da075a41ad20568196904b4c02d03cd20e6903340d34e0a6802690e34831a011a430d30434003487ea41f502f53c0f5037520ba901d40ed4836a605a819a904d4806a07aa70754035486aa4155005530e540654812a431501153f802a07ca41e52172807290d94c165006521d2906940294e192809290094878a038a40c530d140514808a438501853c08503052082900140fe483f2617c807c90de482f200f270ee406e4817243390139201c987b203b240d921ac80ac9f01640e64833240990319208c9803207d241e9217480749c3690169203490ea406a4815261948094900a4879203927819206924149202481c490624c08903092084900240fc4e0f88178903c486e202e2603881d8906c4816206627e098801890f4483a201a24351305440144872241910091386220222401121f080f090384c3610161203090e840684f02840c848242402103c120e09818206824141202081c09c1810081218090404000487fc60ff017f103f886fc02fc7c07e03be20df102f80cf8827c601f01ef1077881bc06bc705780178873c419e009e218f1823c003c43ee20f701771e07701b7105b880dc075c41ae302b80cb8825c402e03ce3839c019c434e20a700271871c031c408e218700871fe00701fb107d885ec01ec4376305d801d8876c41b600b63866c026c403621eb00eb10358c3560156202b10e580658f02580c58822c401603e620f3185cc01cc436620b300331c3a601a6205310c980498804c61e300e310318868c028c7c046038620c3102180c18820c600301fd107e885f401f470de805e880f443ba01ba205d186740274403a21ed00ed1e06d01ad1056880b40734419a302680c688234401a03ea383d405d440ea21b500b5180d4075441aa205501951f8254005443ca20e5006510d28c14a004a21c5106280228e18500851002887e403e442f2303c80dc882e4407203b23c1b200b22199104c800c887a460e9006910d4882a400a470e4806488124431201122009187c403c440e221b100b11f01880e88834440a20322209118044078441c2206101a11c142004221c110608020886046081000110ff083f805f8781f806f8417c203e01de106f0c0bc033c209e100f00f70e0ee006e10d7082b800b861ce00ce10270863802387f00700fb083d842ec00ec21b6182d800d843ac20d600561c32c012c201610f300730819861a600a61013087180318781180618410c200601fa107d0c2f400f421ba105d001d0e1da00da102d086680268403430f50075081a8435401543e02a01ca10650812806284114300500f9083c840e40364382c800c843a420d2005210c90c124002421e2107100310f0d1005108088438401842042186080208400421fc00fc1c2f800f821bc105e001e0c3b801b8205c10ce004e0fc03803d820ec103600d6082b0602c01cc106608130063070460006087d041e802e82074186d002d0406821d400d41e0540194104a08050079041c8303200d2082904048038838310011043082084000410fc0c1f002f0207810dc005c0f80e0076041b020580198104c0c03003d020e8103400d40e0a8002810e4083200120431030440004087c041e000e03c3600160203010e8006808140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3040e87574133a1e9d05b8828cc61a20b4313e4857cc13d61f750ea6855343fe21f330b2582fcc3e7527c9852585cec62a21ff099e4c200410e209d314248dc44133a1e9d125082dc4146630d105a18d92413021da905b68b2c4569216eb0f75827ac2bd60af30f79857cc17e60bab0b6d8292c2e760a2b18d84ad263eba1f7505ba8b42417ea1f330b9085af43d6215950ff8829ac3de60c4a9b24c20043f920c590615828ac2be60bf30525857ac3fe208c10fba4a1261002087104e98ebc4184a0ca5055285f14144a3b5105b887a4c14661d5d05a189fc43eea0b7505fa85fd448122489050087d442a8208b10ff8856c410963489857982a2a491308010fae87ffc13023609168487ccc2d7a0a3d0aca857f418d6168305798256a5a131f5d059d85cec3de615f30535830ac2b2a09bd062c4d8263eba1d590b3482164147a0c2b0b5e857cc2e761f329204c20043eba1d350b8a87c54147a09810b34857f24fe308010fae87bac13d615eb0f79857cc17e6174b052585cec14561ff10f99831643d7a16b918784ebc610e209d317d882dc43c3a0b450eae87a7414660b4310784c3c63e8209289078ce9c43fe2084b06258292c2c960af30f79857cc17e60bab0b6d830ac13d61f3b0b32831643eea1f330b82856f42dc53a718fae826c43ea208d10b3282eac15e60b4b0fe5874ec18b21f330f5e824a25f631f5d04e98267465621d5d0b0e828cc3f8617b3066c87fd4736308f904fe8264a63631e1d19c882d1413621ff09b58c21c4184a0aa519c882dc26563099d0ac448ac62b96162b18184b2c6100217a106308260271630b5d04ce8ccc261630d031468482c616ba3d310f4d87f0c11e61deb0ffa4acc62b761e269998c5d7462420b5c9e98cd4c413a52d318f54879e26a633a3117e087d7474622d610eae87a6c11e61deb05cd890c274631f5d051d858ec15e61ef305f587e6c48632f110ffa4e0c615861f229418c563415453031864c82d6240630c710fca82b0c17c6097d0416830b42d520aa90484820c25ba31d9305394d7463c4e15bb0b938ee0253a3166d0bb6878fa43a30b7b047d85aec17761d270f538b10255a315e505728755c3f2e38d09668c76ec3e4d34d18593893463d760c869c68c9544552128d18b01828f261a3087104e982d142e8a28209ba8c5aec2b4d2751850985aca76a30c2505128b08266a30b450b3248d4614263d518f5d8269c2d6535518414828f24aa33c511f288d94442a1315185a687cca42a3158d1c084f9462eda156d0bef4d9462c8e15470b5d876ec114e1f2716204f146712238509628c229c134e1e2714284e1462eda0ad69428c574c198617230f11878cc10261d1d0b594ee46133a0b7095c8c7bcc2d153391860887d7413a60b450f0e859943fe20a250468828cc16861f33062c87af42dc53a918b36832da5523176d11484ca462b1a3dc09148c59b43c7e156d1c4887b7a49231d8d15b04e2462b1a28919ee08c2462a8e20918edd87c9c77012f118be1828f26e231f5d04e9875742c3a0a330fe18289419b221010bd987bf4132529118bd58599262231dd50b5a484463f2a16b49f08c21c413a60a890ace85ec4146632119d208322a44231e2711004f04610e22be104e94d0462b1a39e11c08c77542b6928118b948226260231543053187cca7fc332e10f134bf863e8a1f329bf0c20043eba0a150bc64af86183a0a1d141048f86128e3de18add8789c41c135e18ec8831024bc308f306454e7862c8e09470b5d856ec114e1e271e804db862f6226e185988260275c315bb04a34ab8612721e969970c56ec3ff522e19ae085aec114e3d010f13856ec3ff609471fb048386198616a29fb0c2374113233610f3e87ad276c31f6d15b0c2e543b693361860085f547ac30ca906204b58613a61e7304b9828ca72c30c0110e0822642ed21f2906204b98618021d610ab08310274c30c710ae983174188a0a450fb8833c43e920be49c30c2bb45c4128618fae87ffc3ad6155b065a85cd4117a08829dd0c7d7413a615dd0eee828ca7b43096b05b5823cc2be6158b0f458ca8263430c01062082d845d430abb0b5d821ea4d431db10fd883414116132a1843887ec42f621df11a50c2a2416e124a184388274c133a1e9d1050c2dc4123a0a329790c2aec137616bb0add8289c154e280110904f486157609bb0b5d856ec144e0aa71e804c4863d3a2c209090c56347a013e2185d9859925c430abb1b10c5aec3a4e3b809d10c5aec3a4e16d29910c224c2d5922218b4e82a745843087104e9878742c3a282185b8828cc2f160bf3049d4bf062c3a0a329be0c3004438215a10fca826d267831d3311e0c56cc14653dc18fca876d25b8308f30e8d4d70611ba0bfb051385a8c63830c7d044c4870612721f189f60c54cc3e852ec18eda821f42d4526c18b5d8289a75830abb04dd85aec2b761d27055388e0269831d2705538b1027183087104e9825ac3ad608f30f798562c1876159b1ca085d7416ba3d41850e830746a830b710ace828ca728308710ea482d2416e121418f4e828ca7c83081d0bae825d45602099a9d20c23cc18752a418af987f6a64831e1b05798266a78830af30f0d4b106488215d29a20c5aec114d24418f6985b4c1726304184f1878ca408315d30af1832cc2c5937819ec08574a4f03082704be4ee0617c61ed295c0c599467030c2505b848e066d0215d29ec0c289c3c4e16bb0add8229c2e4e1ed30b698578c17261e329b40c5b4c55021fb30f194aa0613c61ed29940c7ef43da5228185bd85aec144e35010b514920613a61d1b061d822b441030a9d05194fc062f2a1eb49780c2bcc3c3616cc9380c28742d993b01847987a6a56030af30b754cc062d220b709180c24cc3c653d018b5182a8c6a0315d304618e4063c461e329480c788c2d861e329080c5f142b520cd89700c574c124626018461878ca740309450be483162640308391e0048806158616a29e00c5f142b520b589a00c7bcc1715240184f6854fc500315d30eb982dcc3c65) (ReplayFast.packedGroup 6 0x1e2305ce8749414e53055856285f443cf13f9584008322c3a960ccb1dcac7ec4572b0c19040c87d0469293d958400830ec2c76093b047987bcc17e60c8b0ea58332c2de6178b0fd885ec4183208190fa08bde4692b0c390a944925665420b5c9c4ac776c4fca17da984ac274c103a175d0f4d8566c11e61ef3061d85f6c462b1d5305a98b456122635158b31828ca4a2b28011e804e456193a0cd504564c45611ba15d30b218790c1145361585f98262c3f613a15855d85aec144e2200910ac587442813c158ed38225c10021f5d18528d7943fca08150b9a825ac3ad627e5847987bcc2b36175d05ae8f7963c3a161d1cb24d7963eba0a9717b285d7416ba081d0f0e8587472ca08f304b58336c3bb636a5051e8280c156a0cb50f8a85bf44f4a1e530f8287b8a5ecb08010fae87a6c2b3608f30f7987dcc3ad625a496b2c274c3ffe09b306114e59610e209d30ac5830ec6a813e6584e982e6c3f3608f30f7987a6c2c7630649132c274c12d61d6b1a32c23cc3de60c3b0acd8c1962eba0b5d1fd2c587441012fa58bae8888416b927a5840087d7411aa16fd04c08f6963aa61f731ad2c23cc3bb525a59b52828f4140631a5865a82ad411aa1f1504c04da962e2a0903055a4ea9610021f5d040e82c547c82175d060a82ed43d3608f30fb54c29610e209d305cd87e6c11e61ef30f4d82e2c2c7623258bae82d743c3a161d1aa0494963e261d529c92c20041916096b0f4d85ec42e6a38b10bae82d743a4232a10aea8762c584b0af30f354d0962b8228049212c587476093825958287a1a504b1fff06658796c17d20c19051487c0a4f8b0c010f60857042c5933c58438831c43fda1e1d0b8482dc43e1216f094e2c7d7418763b450b1d4fb16180215d31dc08749c164e16bb0f5d8301c114e15a70b638b21418821ec10ae0881043c66172505c989d16173a0a729da2c23cc3de60ccb0fcd8f516728a0a3c96a2c29cc17f216e892a2c780c1831394585818a7e2528b1573056b4c5165c020aa30f13856ec128e21109322c26ec748b295914004a9163cae1797054b82d5c10ae08d7040e822146b0a175d1022c7a943b4a0c651bc2cb58467320c3b049d823cc17e60c8b16c2c5e2c5d0935858f4d8566c11e61ef30fb98562c2d162e858400821c43f6217b1066885b4456f122858eb1854a2790b0b2505ec4b216180215d3065087c8455b215d90b928d6e42d312f0584388562c66f237989d82c5d8c3e652b058b5d8749a660b0a910f188de627a0b0ccb0f2d8fce43e060a189c82c28f43e06310585cd823cc3cb53e058aa2823442cca15b10f5c82de43a713205854582bcc2e553c0584a285e62580b0b71051982314700b16250b324a016180209c10f608ffe618ba1d850ff187b4c164e1ebb064385b1c178e1e791020858b4158a1f1c94fcc28a4143131f985148ebe417d21d790e9c4dbe6170a386117304ebe63eba0a2904dc87cf414313cf9843887d7417a21e1d04f887dd42b2a16bd045e82d4a5ef30801043882b4411a22b7984c08cde63c620b7091bcc59e43cf216850b9c4d5e62d7608a710904e5e63bf20a7894bcc20043eba0ac9113c4f9e617a21fb0973cc7b04188136798f7985f6a4cf31e630ea287cca54f31d9b05f987eaa44f308010fae8332417d21e76923cc310470f31523156c4a1e6124617250f9182f945f7309270edd8311a4f73098d0f7a4eee6138a1e3295dcc5a6413b133b98b2385aec114e280111f04d6e63d861e3292dcc2aec137616bb0add8289c154e28011c184dae62e0e1e87059c85fe255730b2906204cae62d761e86915cc200412821e410edc4d2e63ee608f304054e2e611e6158a945cc57142d6530b98b4c87b624173156d0f2b4fce63eba0a190fbe82fa24e73163b16b04ece62ba21ff0959cc56343baa38d905618b8e25a731f2106204d4e63c460aa3051385aec3a8e1f470bda8f3625c730c01046e8574c43b216a305138589c3c4e16bb0f5d856ec15760c070ea387d1c114e1e0704a385ed42d6a15c1062087c84161a1e230a91878cc3d321e7d18ecc27142cb121d98bb98a0047ca208a70b5d8591c42212ad9860087c8419420bd89e6cc2e741a192cd99f288a744172a31109c6cc854468221647106ccd10450013f5995c88566a5eb308f3061d8b5824eb3152314184ed662b12162505194cd6618e21d89042482f925ab30c71050482c2417c939598671826e252b315bb05534c5662b2e1fd904cb4f96615821fb11a4485fca4cb31f270edd8be6254b30cab047982caa44b3087104e985bcc3de60b8b0b1d82dc41466154504128ce625f33080714084de6610e2158b0f258cac416e133998fb985bcc11e61ef30ed5858ec783139998ffd8a042533309c30b2c4c66617c60ac30f6989fa43e4536999d708789a4d330c010eec85a8413b13299866582b2c11e60af3049585cac71331d3904dc4a2662cca30998479876aa413309811f8cc23cc3ee52f198ea2859926e330ab305f249c666c4208a69d8cc28cc74821e9a998cc2ee41656172b047982bcc18760bab1e0c4a4662b5217c5108cc25142f920be91b0cc332c2d9608f30f79830ec2f563c1996b08599258331fff140c87d3c2f060a4e940cc7ffc3f060c4304af4ffa62ed23d6097f4c7ddc10a60c0e93f4cacc42e4d3be98b5d87b1a57d30801043887d7413a61f730ff98222c2b161e4b0fa5858ac3bd60b9b0b2d8276c187608bb1f948266c3b360af305f98212c3f9616eb056d874ec3f562ea9183482dc4168a1ff11934828cc3d3a0a250fe185ecc2cca1ff5066c85bf416421579051e879a413021d431b244c9a63eba0b43062c87dd43e6616b904de833342dc53069840087d7413a6099d06128cac463520a330ba282d0c18b21f750660826f413021d211e984c6a63eba1fc3145485eca5d5308710fae8274c2c3a1e1d1da88928414660b710fe185ecc656228a98ffa833643e5a39b09f94c21c413a638b110948cf24193a1d5d0b0e8787476a20a3305b887f0c2f66092d1958484a610e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32c39f8c87a6a4587166104c04f30e54821eca9661c9a345bfa0a8b0b4587a2c13160af30f79857cc17e60adb0acd82dac1076175d055a82d4c3a6616bd0f714e50e2be61eca94a1c229c2d760c01043d82fec2c0e0b19044c8556419420b110bb04f10e6ea20a269621cff8416313443858c83284113138438e8e89d425087292d055d4c10e17f617fb0b5d87aec180e1e070f4c85962570709c30ec685a8a47071f5d0fff82a0c63053583843883274133a2c7513504c60e3b7a0a3c90c1c7d7413a61da30bc64da0e10e21fb10bd887d4411120b709141c30042b822c838bb08ba841881248399e287aec2ef52883840089a3450fa17b09f81c5d7416ba2fa51ef2823cc72492b038bae8940c16b923038fae8274c134615a30aa94940e143a0c1d1cb24a40e3be20bd09881c2f8c12f921039dfe87d7416ae08d716b0858ec3de61f9b1101c2cf414793c0385138589c3c4e16bb0f5d856ec2e0e0c870b93831e411a61f930b9c4eff616ae08d7059e88bf247fb0b6b0af987a2a5bfb39fd1afec32d458fa0ab49cfec25ac3ad608f30f798562c2b3637749b7ec5c1c3d0e0a050b0285a14167122fd8400821c43eba0a3d05cd85e6c3f360c5b047982bcc3de60bf30645821ac12d61e6b05c5877cc3f6217b117428fdd4151a0c8d1baa822d43a4209810aea87d4454fb153105b84c9f63eba169f0ecf828f258fb08010fd885ec41182287d8e908260260fb1f5d0aee8777417ba17dd066e8225c3aae0c9711dec8b743bca1d6504728c8f4471a1697062b830042cae09c3176687c342a460ca305138589c2d761ebb055d82dec1a0e1f470f038e4f42ab20bc90b9482aa42d521e970ecb83104696a0b91040c826a417b1393d8600831c416221711062085bc4172217890b868568417b1323d8f528769418ca2d6114268ce641876093b0fda8270c11e60bf306458752c1996086b04b585e2c3f623f55174285d446eaa2235055a87c342d2e0cd70ecb8795c3d2e3e2d0a918a83245bb384d0fda8270c5cba1ea50ed2831945ac23399061d824ec11e60bf30645821ac12d6178b0fd88ba146eaa0ab50f8685a5c2eae0cd70a918fcb25cbb2ecd0f86832342d2e1757066b8548c785a261d0fb9833cc2de608f3057987bcc19161d4b0665821ac3d360cbb05c5858ec3f6217b114ce8765c198a331c94cec21c43eba1ed10568823446eaa0b71045a832242a620931054485bf419fa27a50bd98255c172e0ad71dd08214c2ee60933065189b0464a9331d843887d743b2e3f0d0f4b8b4d4446a09fd0668822d416e21f4d0544855724c3b080119f68562c11e60c8b0ea58332c10d61fb10bd8889d43b2e0cc51f8687a5c52ea22350a9085b44130133ed86388574c3ffe3f2d064587a2c131608f30af982fcc2cb61f5b061d87b2c1076316d067287994138a1ec506518289c2d760b7b068387d1c114e15a70b78878cc2f221eb30fce85c3417b20a2305398255413521e130afe4c5b664da1e970b9489c34170a1e85056b89494172d326d965682b5c2ee60ca305138589c124e16bb0f5d876ec16f608a704d38311c13063ead0ec2826143b2e0b970fd483064103216a50ad2830a464193ead86388574c17ca28790592878cc2de20b1d04f185aca595b1f5d05a98754c3dfa16fd11aa8758c40693f2d8fd88fd545d0a17510ecb8795c198a3e2d065187b94500208a705548a4b62c2616bb0443879e27c5b0a270b1385aec3d761707064382aa42c2623789e16c7d7412d60b6b0479857cc3ee6158b0f4587f6c7eaa1d9706628fc343d2e29350f7e87ea43aa60b97056b824942d0a177305f28bee419452ecd93468f23411e6158b0bab8335c719a1d6b05b587bcc2be62e8c9c66c20043eba0cb5055a85d5413fa16fd046a8548c131a095704c082304192a0cc10fd88795c3d16098b0af982fcc3d96083b040c8754c3d2e0ad7150685dcc3f060b8504768de02709b338d1426c7a943b4a0c6516b08ce64187608f304b58d1d42cad338d8b2b88e36151a268d1a3a8d63612d61d6b05b5823cc3de615f30ac58ba362b361e8b1bba49a363ee616f31546c23cc3de60b8b1fba4f2361916086b04b587a6c3f620ab50bae87d346ea93f0d8e94856141586270d95068289c2c4e1e27049385aec3d7615bb0edd8229c3c0e1ffb06238a0042cb21d8305f282b6416312a0d8ec18228a641b080116ba8fd54130208f3054585a2c3d1608d50ff9824ac19560af30f79857cc2c16084b0b95831ac2b360b6b103a8d1d4116a1ed10f0888bd43a7215b90ba687d8c2aba1ff11cb248bd610e21d3104fc85c847b6a0a930f448ee84183a155c9fbac322c3d363775924a85d724eeb0c01055d8301c1a0e0c410b4c89a625aeb0c8b0435825ac5d0a207494bac562c171608f30f798322c10d6096b1fca85bcc3f6222758f6882b4440e92c758fa882dc268eb080105468c69270eb16650af887ec260eb09c1052c481d610020981046a832d4116a0a8d0eca4aed674aa0c0099dac7d44476b1d3104c04f6d62f620c8b0f45823cc2be61ff30f0582dac2e423b550ac84dad611e626b5864587ec2756b34b51e5a4aad62e0e1e87059c87fe2796b0c390be48fce2696b0ccb0f65823cc2be61f73105ac562c3d163f54979ac55143c3a1fe10ff84ecd62de21e3305c985e7414e53d358b4682d725a6b2b9504004d4d63de61feb04fa85a32526b08010ab582dac2ed60af30af982fcc16961e8b04e58ee52446b08010fae8dd54116a09fd15ca4e0d63d362f65181ac23cc173520359eea820ec17e6098b1dea49f563a721eb89deac200410e21fb106288b3527bab1f5d04e98754c16a61efd0b7e8244c3cc60a33061d823cc1996086b04b582064116a0c290eca4b3563bb6083b047982fcc3ee6158b04c58fd563f622f790bd84dd56100208c10eca4ed56191a1d55065a4cd563b2a08b491aac200415161e8b0579857cc16961ecb05b583064103208b5061c833042a513a55865082ba254ab08b10bd84c9562ba608a70ad38a0043c66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33111dcdad418753c3b84388274c4eb61d530ad9876cc13660b1313ed82dc46d6a158a93edcaf6c47b60c1895edcd76c143223db8f65857cc3d161fb09aedcdad43e96162b04b489b6c2cca17ab0f7985a2c3f6126db843887ffc2b3208d9044485a442f62168b0f4587bcc2be61feb0acd82dac16ba08b50b4649d6e6c2a083a9dadc21c413a61fff05a98776c17b617db0fed820ec11e60af30f79857cc17e6158b0fa5858ac18761e1b0bd587fac2b361ecb05b58262c159a0a19060c822d4143a0c1d040e8940c16e20a3305ae858942f6216650498822242b320969046c87f0c2d192e9b8400821c43eba09d30fff8dfac46a60c191ca987bf43f520afd05d4821a415c21ee10f388754c3bb60bdb0bed820ec11e60af30f7982fcc111615ab061d822ec3f96175b0bd58566c1316381b0ee98ffac103a1743042c832945fd617b29c0dc274c14661e250ba2859927fd7155d17f5c2a7454a937eb8fae828f4173608f306458776c16a62cd3046687ec24bd71f5d041e830f41a2e08771e094fbae4c163aeb068b821dc47e53aeb8400821c43eba09d317d587a0418a216510f28878046a961ddb05ed87f6c11e60af30af982e6c187608bb05a585cac18d61e1b0f6582dac14320c1916a5827343d9a09bd060e82074147a152905198265413fa1efd057e856e4196a0ca5052e85eca5f570801043887d7413a6394b054085b8413c216010580859c43ce2354b0eed82f6c2fb61fdb041d823cc15e61ef30af982fcc3e96092b0ad5877ac10360b9b061d822ec1696172b0f55831ac3c3617ab0ff58566c3d960b6b04c58286418322d4b1b6583074103a0a3312e58337413fa1efd0fd482bf42a521d3913e58297417660a9d065a859946fc20995065c827324f971fff05ae85ecc101a0ca50b46856e43e9a08b492e5c7d74147a0a29046285994144a082504b44db2e3eba155d1a65828f4137a0acd0bc6874b42f6134cb8fae8274c19ba1fa905d4854a466960bb3054e859946fc20cb90f664cd2e13a60a330f128bc625a97096311424d52e16a6096310d94e52e3eba21731525823cc19961ddb060c8754c3dfa2bd29525c274c3ee6158b040d82e6c1876228b102582d4c5c1635149025c200417b617db0fed82bcc3de615f30f0d8566c3d96155d050c830644316098104348ef4a4317080104e987d04198216cd0ae685e342cc620809145c200410e21f5d04e982874183a0b710519858945c160bdb0bed87f6c15e61ef30af987aac2f561ecb0b3282864183208c505148842e18523213051e4b82e3aa6091315e94982e13a60c8f14bc8332c159616cb0f65823cc15e61ef30af9830ec3d5617ab0acd87f6c3aa60b530b318758c726523f3840087d7442e63c330eee88d4c14320c190f7e821a415fa1d530eed82f6c2fb608f3057987bcc3ee6158b040d830ec3c36159b04c087d0419823d730aae85b342b9a178d0b318928a7ae70871050e830744a060b711dd0858947d4521738400821c43eba09d30ff2828542b3e0d010f6e886cc3bb60bdb0bed87f6c11e60af30f79857cc2b160c3b05a58786c2f561ecb050c854a43ac609cd0566877c419720c1d1169486ce13a61d5305a98598c3ac62f330a948286419960acb0b65823cc15e61ef3061d87aac2f56159b1c994bcce13a61d4b05a585d2c11e60af30f79830ec1756099b04d58e4ce14661db30ad9859942aba0a1d04624d8ce137a16291d19c22d4164209809919c2004486608709e19c7d7477a616dd10f1490ce2aba1ecd0566823042a521dd1065c82dc4131216649de9cdf8c57a708710fae8274c16a62cd304b18598c3ac60a1d051e82e6c3f3608f30f7985aac3b560b8b0b1d8b01245a70b711c02828ca59a71f5d04e98754c16a609630b31828f417361f9b047987bcc3d36163b11e08557246a71ecb1f29857cc2cc61fdb05a94e54e3eba0c191f4987bf47b493e5384e98332c3d9608f30af9830ec3fb60a3304898754a58a70b55065a4d14e103a0a8d0bae4e14e2b0620e09429c301c1a0e2bb89029c2aec2d760a270ac185a8a4f271f5d066587b2c11e615f305cd87f6c46060a3c92c9c258c1052299385a98f30c143121938ba2828ca7d27261304004ba4e10021f5d06458332c7f2a3de30bd887ec414320a3d0a9087d0451270c5b04c082fcc3be53f138fae8f78c11e61f730ac58ba143d16098b0af982fcc3d96083b10094e44e19961ecb0479857cc3ee62e138ac587a2c5d092613850c830643f923213843482602442716fd045a4f04e3bba21e29609c23cc3de60b9b0b6585f6c147a201392f1830627fc7096305a98df8e3bb6083b047982fcc3ee6158b14d14f78e3eba1ddb1fca8978e3dfa1d529cf1c5574147a31e3981a87a6a43c71f5d14b1823cc19161ddb1181828f43f360c5b0f7982fcc71c534e38fae87ffc720938e385c5877cc5d0930e3843887d746b0a29630aae823cc19161ddb0bd887ec446060a890668828f457860b7094b1c7d743ee6158b05cd8ba14147a098b11818a98e17e6083a9931c326c153608f305798322c19e61d8b17424a18e2da23e589831c7d74694608f30fb98562c17362e85051e87a2c72863f389ed1c26343c4617229ad1cc68c10e125a3866887ec2734720990eed4a68e13162e8498d1c562c67023ea384e9830ec117617b305194ea8e2c7609810f7985bca45470a2505194f28e132e0c390f4b4d28e3ffe3d049251c2a74774138a38bf1831e251472a2306384c28e110a0a8506674fc8e10e21f5d0544856742f62098b05f9820ec4606155305a982df42b2539238600833d43dea16c10f5a85834181a1dd505588252254470c310b04824244f713c23846e8574c2f460863063c4e08e17aa16b49411cefa42c8d30238ba887ec240470c01124882a842d6937c38b54855624f871e490b864ef0e3fa20c4095e1cd0043f3533c392f0832aa478709a10b864f70e17362a8d0fcd4d70e3e4616270f5d8781c1552155890e1c31c411ba0b890bc485c342ffa0a729561c55f477f9) (ReplayFast.packedGroup 6 0x232f04c782e145e1d232f8fae898bc15ba15dd04df8577c130a0b850ec2879bc169e202f0f57498be3eba3ecf04c282e143b0a31771de785b743bba0bdf0467876bc405f1ed11a5a87ec445ae3f1906454ef3e67322d61061d824ec11e60bf3064585e2c6fae2e8506574c73e3c4e15bb16674fb3e3f7e339916b0830ec127608f305f98322c2f1624e69667c251c2f2a1db49267cad3c2fbe1e1f0f8b859dc131e1fbf04df8de124e9f0aa3148085a8a569f2c771d3b8d1dc509e3b8f042885e9c3dae0c3705db829dc67322d61061d824ec11e60bf3064585e2c731d3c4f86618b13e2d461e270add85c9c756d284f867087e9c14ce17670b0b85c5c6f0a1de69dc7cb984531e1d270b9385aec2b7608a70f1388482731f2e850f2b4a63e3da616d306318784c4cee0a270f1385aec2b7608a704a38b104756e34b71d878823c3ace08f714874823e5e1e1da714874bc3e1a1e0c8f1b0c8a5e2761f080104388314414a216510beb8775c2df22a590adc4a43e10e209d313fb87dcc11e60c8b1a07821143bde0c1f0fc7874bc67ae1fae9a07cbfdc2f6217310498828fc107e225905574bfde3cde31769bfbcc8142b7127f784008300411ba0b3d053e85ad415420c4105208260455ee1f8f0e9787ebc2f521d311beb8cf0c13f12af79c7b82d3c119e0b8f0bc78b584642237d69c7bc7d745eee15dd0f378cddc3d5d2f778fae8c5dc46ee1ddd0ed78cdde696a22d691bbcb5841876093b047982fcc1916178b16b34c5de2a5e156f0b378b9de3da23677911d8b5824cef2fb7046e4e9de11ba0abb102985aec3a4e3280963bc9edc68ef1f8505b3820dc19ee0bef0b0f8de142ddd2fb78fde85a8a6f6f15a1062049ede11ba2ab70b5d8229c636e17270f93856ec3b761e270aa38bb02636f1ed311c08dadc6d320aa29b5bc237414fa1db49d5bc5f8c3da52ab7846e8591c3a4e1db5053e87b4a696f15d30bc98c102716f1f5d0be48a46469460a990b9e8f0126e6f0c4d199b8acda766f36f914484acde3ffe1f56999bc215c5a6d23379b7c82e1451212d378bcb8cb5a6a6f0b850fc787d74130a1d850fd7874bc67ae37d7064582a2c3d1608f30579857cc19560b9b0b9587b2c75f230d7051e8ff5e16fa1f7d057c4df5e10021fb10bd882b44476933d78fae87dcc19e61df3047982bcc17e60ccb059582aac18b63af9051e87ea418320b7d057c4cb5e16ae2a56916bc7ffc61ae1f030f2d8756c11e615f3105a4c35e10020c19050c85ea41852098093abc5f2c3f9608f3057987dcc2b160a8b1faa4d55e11ba15d305f187d4c3f660bfd052987e54406215ad0b5a4e95e11e6162a952bc200410e2205706288294410ee2d61061d823cc19160bb0902bcbf9c17423b97056b4de5e157616bb1ae04ee5e15da29970ff38583c117e3399144882e1459621d4e94cbcea5c1a2e2ae716b0830ec11e617cb17734ea5e712e0cf70b0f8ce6455ce3e6705c28b2c4109d389792f387d7413a6098505c2876144c2e0c3d04d18568c174608cf0ed7855bc59621f730679823cc15e60b2b0555826e42bd20af8930bc20043eba2d6119cc830ec11e60b2b066d8ff9c19921ec904ee8e56416ed3fe7965887a5a5fcf08d716b08d86467320c3b049d823cc17e60c8b0bc58fb9a4bcf35d11dc08749c2d7608a71e804fb9e3b4e3ce69773c5a8c128633a705618799a55cf1e270add8251c7b813ce79ab38cd9c131e24e78400821c47eaa17b10fd885ebc2d0a0b6f0e98824c456cf2c7504c04cd9e170a1d8514bc8b59e7eaa1d969ab3c755c52ce29449cb3c54c42f61296785768c59e6ba23e6690b3c5a7415593e679dc08749c2e4e16bb0add8229c13f608471d308f40258cf15a90bac4d19e3eba15a9148c82fa42a720cbd057c82df4147937a7857689c624f4f08a71dd3c5aec144e20e099d3c200410e20ae10f70821626b4f1f5d061d858ec11e61ef3066587e6c678e0c19050c8259c175235509953c20a4143122a78fae8274c3a660a631cf14929e100208710eed820ec11e60bf30fb98562c13160b710fd885ec4464f1f5113704f49e3eba09d3066587b2c11e615f305cd830ec3fb60a3305a98754c14c62a278b89828f2644f09d30519830ec11e60cdb0eed87b8c16a52827850c820a410021f5d050c830643f920ba90ed48e71a678f16f30b6587e6c5b8f0a1904148be1a4b8f1fc106204e71e51260a3c94e3c21c414e238c70ba285994175617ab057987bcc1616168b0b65828643f9217c91f3c4e31e7a8e166505d585eac15e61ef3056d85b2c2fb60a1905a985f247c8d3d4784a28b91c11e60ccb066d8776c14320b531f23c20a43dc52e4784e982e6c18760a3313c382f6c3fb6083b0579857cc17e60b0b0f658262c14321fc91f3c4be1e3eba3e93051e49e1e10021f5d0ea982d4c12263687068087b743dc60adb0f6d82bcc17e60a8b0f858f9e26d0f22030fae49a1e10021f5d04e987ffc7dd6259312f58901c199216c904338240452f20ccb056585b2c3d9608f3057987bcc2be60c3b0b0587f2c2eb617ab0acd87f6c3aa60b530b31828cc3b6615b30b3285574168a081d0ba1858443f3124078400821c43eba3efb0f40831444d6a08f305cd828f446a60c190f7e89d6c3aa52dfb851e828cc3f361ef30b1d4a7ee3eba1e9b16098566a7df708010fae8274c5d361fe5040a8285411ce088105ee8ed6c2cc62e3b1cdd8a9ec5af6155d0f4d8566c11e61ef3061d85f6c14661db30ea94b5ee10e209d305d9828cc1876093b047982fcc2c36178b0b668e9ee19a20b70953dc274c7776155d183d8754c2b660a3318688a2641875307b8eed85f6c11e61ef31cb285eac66a13bbb843887a6c3b3608f305f98562c3f5625bb99a882dc27377087104e9829c47276353b047987d2c2c560c3b1cb2828cc2aba159b0ecd87bcc17e6168b0b6585f6c3f560a19060c8754c2cca09b30589856642f6209690444823626a771e9b1f08855727277087104e9826242c4a3b190aae4b8ee13a60a1d040e823347876)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b064582e2c3be653a1843887ec47eaa2e8514815768610e209d3052e82874183a3b5905b85168610e209d30519854743b6617f10b325468610021f5d0b8189a1cd642472121508286418321ebd0b1482d4c3bb61fdb0479857cc3ee60b6b1d1950a8610e209d3066582b2c2d961ecb047982bcc3de615f3061d8226c2f56159b0fed82d4c3aa60a630519856cc3b66155d0b3285fc42a3947218fae826f42d7a2992b590c7d7453f66a21060c9b884ea4208692d60828f4606a086aba90c20043eba402104c087dcc3be608f305f9821ac3bb60c5b0eca8754c44260a3cb710c7d7412d60b6b0479857cc17361fdb12f1828f2d443087104e98332c2d961ecb13c9823cc3de615f31f298326c2f561fdb0ee982d4c7a4e68218599874cc2cca155d04c48767280431f5d23e0828643d9627930af987bf43fb61d52a3e0c20043eba0c290660822d413fa0a3d05cd85e6c11e60af3066d8776c3cd60b530ea9857543dc60b2d11535a7063eba16dd0eee87efc4f26170311818286418321ddb041d823cc17e61f7304c59cb02b5830801050082c8466a972c1938f82002a583358d0b9a58b061002087135a085a043d020c510adb821dcd18164c19a2982074162a2f0104cd5a3063eba08850fd88322c3d1608f30af982e6c3d960b6b150f8286418320ab5065a826f4da016b41842b98504141e0d0f064782214da817d4184e9854cc15c56d4194bc8332c2d961ecb047987bcc2be6158b061d8566c3d162d611bba5850611ae7840a0a0dd90410e17e41944185cd2bc8308ed15cf5b90668a632411b7f5d9062b161d1b262082dc28c8308d125205e9062b761726ad20c5554193a08aca520cdfdc3f6172418ef885472a48308010fb98746c13020b310faa85ab29883153110b35d10678820a8aaa20c287419a21ecca220c767412b9784185ab8bffcaf0168418fd287a943b4a2d611b0c830ec2c7608f30f79825ac3f365300abc0c2214bd016781840082804192a0ab50b9a8780c543e15d5161285e6a87031f730b79823cc3de61e9b3ac0c58ec2eba2bbf05ae516061876159b20c05660617361f9b047987bcc3d3661818b1d906062eba5a8105ae57a0698026f0131409e40411e60ccb04b593404a6015a8184388274c153a169d105054a06744236fcb140c2004717e098132408a87c17361f9b04799cc02c9032aff0f79858ec5ac2175d05ae8f684c1015081851c8565ac1035b0104005020610e20bf10bf883162de031f730ef9823cc17e60ccb04b58316ca6015b01865a82c84463e0c18b980c7bccca0153018fae8a87c523e0c19065a9b40613fa0a3ca680c7e6c3de60b8b3280c58ec5ac23f74bc80c200410e209d30ac582e6c18762a1f16b085d7416ba7a0105b8824742fe20a3305d990802f403080104388274c14e209891cb285ccc840316651b0c85eac78be0a18a600c20043d36159b047987bcc3ee60b9b0b65875ac543e0ab5157f828641982098097ffce17c74be1e9b0acd823cc3de61f730b45875ac196a0ab504428b1f253ff28ff1c2f8e97c3d36303516bf4dbfe162a241e937fc5f2478093aff8f3e8237255ff08010b65875ac18320b21065a4d3fe2d860b1d0f7a4e3fe2f8a2c66947fcbefc543e2d7f13bf8562c66fe38be93bfcc1fc4cfe0c3b19bfc7c5411e6096b055a4b5fe3eba1e9b0acd823cc3de61f730eb58f9fe68ea0ab50b8a828f24cff0801183f830ec2c7608f30f798332c10d6096b0b7988efc1301307f84388274c5ac2232497dfc7e6c614a27bf8f7989ce2777f098d0b2b4aefe10e23d4104e948efe100208710fae8274c156a0cb5046a82c8418321fe90fd2826f416ba175d051e87e6c614a1ef30eca858ec7a8124bf8ace82dc2717f08010fae8562c171608f30f798332c12d616f30fcd82604543e0ab5065a823541642279e9c9fc200469be3a5f181f8e8fc67be158b111f82e2a747f0801061d858ec447f08f30f79825ac2de61f9b04c08a87c58a5303f90ef8cf7c1876163b047987bcc12d61f9b1eef4cf7e5ac225df0bae4f77e543e29df054a82ad24bbf2d61125082d7253bf1f5d150f8e87a43bf1f5d0ac582e2c11e61ef304b587e6c543e0ab51daa82a54147934df840087d743d36159b047987bcc3ee60b9b0eb58a87c156a0cb51daa82d547abf0a3d054a826026abf08710fb985bcc11e61ef30f4d82e2c2eba0b5d0f0e8ee4274bf087104e9857b43bda095c9e2fc33043de61d6b055a4917e3fe20b709c2fc21c413a615ed0ef6824fc12ba31e3150f49e7e147a09bd0ff44ae7e6ba220e099cfc9e9c4b3d239f8ab98d87c2cca359f984c82e6a4b3f0ced162089fa470a5319f840087d743ee60b9b051e821a413fa09810b68832543f6223fd045a4d27e10020b210a90822d447fa17b0904fc20042eb208d90a90826424e3f17b10fd8854843e820980918fc7b2c139615f305f987a2c2ed635fc948fc7d741996096b050c826f41569361f985887d724c3f2a1f055a4e87e76aa0a3c950fca07c3eb9321f8645825ac6bf93c1f9feb87d72583f1e9b100f8566a483f081d05664e07e6ba22200940fc2c0c3c060a3c900fc23cc3de61f730b4588bba4fdf1f5d0414828642e7a179891f7c76a413013def9abc8d7025bdf081d1bd74d7be63de17df04c787efc6f0931ef86768235c76dd3eef843887dcc2de608f30f798322c17163e6e9177c20043f6217b10b6889b8249df17310b7c4e3be3c4e15bb0ffd89dba41df1e5b0ead823cc2be62e1293b7cb98470dd3b6f84388ce645ac20c3b049d823cc17e60c8b0bc5899bc2fee080f1f37c7ec42f6215311d3d499be100208710fd885ec45d0a1edf0598854c456cd246f9dd382aea70df08a9044c4a1be1802179506548dedc3d692faf9ff4830026f5f088d064e82572775f0b3d04be82f24694523af8400821c4499e3eaf1c578314412e215b7043b8d9da7d5f08710ab88285c1a2e15e70f8b8b5843b0a0c3b0ab3823cc3da226b49c57c21c413a63b2f0422823dc3bde0c1f1a9b8787a765f) (ReplayFast.packedGroup 6 0x15650fb282b9414721e3928408335c2eae1d570fcb8235c2cae0a9704cb9fc243b2e5a49065282d142e8a61710f599c8243fda0a5d0661915243c661de30b598269c3d76162705938260ca2914549845385aec144e1d2704c185f8ca293172304698770c3c2635a30bd9823cc19760ccb05798a09c2f362a1ead24c21c4f3c2480905cb829c4b8920933066192122b89309d33a708a87c17361f9b047987bcc3b56163b115185992909309d327448cf1c504e74e10f798332c3ba6091d0b4d8566c11e6155d05cd8596c113a1d9d26c48260c2ba670890b91878cc68820a26a6c4c7d742ba61dc30f1182c8c3c660b3d0bf18229c147a16bb05d485d542bfa1d270f098234a9d13080104e98a87c1736179b0fcd8316c11e60af30f7982fcc19161dab0f4d82a6c1716163b0ef985994144a0a33048e855743b3a67611b705c2263c4617931ed18f10c14e57f0984388274c3ffe17c904a28a46490120a712a8482c0c543e0b9b042d823cc2be60b2b05ad998243a5617430a998e262aa13087104e98cf1c504e74e10f798332c159632990415823cc15e61533062c824ac2e5609f113ea59826199617cb0ed582fa44dfe1d590b325c82698122a1f19e39d3843de6159d0acd855729813087105cd87e6c11e61ef30f4d82e2c497e155ca404c21c4bfe22a1f19e38a09c3de642e0aff8c21c417361f9b047987bcc3b560b8b15c05efc618e215d3062e8335c2eae0ba7064b8755c3f2e08d70b2b82a5cf7c242710abe87a0c2c4620e105138589c3c4e09270b5d87aec2b761dbb05bd8301c3e8e08a70ad38781c134e1dc70b938311cace246711e279ddc417ca58f10b78968c410121e331e018764c3fc641e0ac78c31c42ba60c5d10e182e242f121e330b8685b0c70860c350b765ddc618e208dd0ae99f5c42de21f250524879243c66170d0ef185ff411a57d718ae9968c43c661eb30e9285c94172e15970f4c9e784c2e2099704e185c4412b1617184e985d141466163b1ad3939c63de61f9b150f559c63cca7a712338d7b843b2d7a7186388574c158a16c50b78878ccc4e31f9d16e8509c618e25ce1287095784e3624fb10f22823943cca57d104c1883844f4e0a270b5d85c1c2b4e0b39056285b149ea14fb18ae98317413060cc3107089e9c144e16270f1385aec3d7615bb0b838269c3b8e17270b9c82ce42fc63c4f046985e4c10a61e331c2185bb2e3630c710fae9c8c4178a1e650eb282cf413060cc3107089e9c144e16270f1385aec3d7615bb0fdd857ec180e15270abd8781c190e174704d3831ec2e4e3ead0acb87a64ca620997239885bc4be627de10ecb57cc618e277e10bf18582412127ee1043c51cc611ba15d30a9287c94172e1e33148c8278c2d661d97043c87474efc21ea90f3e8a28aca630c0106388237412b21659058885c442cfa0c410b788234c3b2233590a9287c9414a60ce9051a823843b415a318b618778c163a16b2b918c2004b1a216310bd88322c15161e8b047982bcc2be61f7305cd831ac3d960b6b150f8286418325fd12db0858a413015fd18fae8c67c147a60e1103a55f4618020c710ae99e7443d8a09c50b7887e2418920983107089e9c144e1e330b5d8788c148e1f470ad396742f3a351d104cb567462e1a0a7304d09c7463b5a1634a8e8c260c41c227a705138789c2d7615bb052387d1c2e4e6ad123f08765ab5a308730b865ab4618020c710ae982b142d8a17e30b78878cc11a61f8906248788c1726170d04d0858d2b1a37351324883004130620e10f13856ec18f608e10ac087d829ea36e510b785dd46180216550b6087bd28ea30c710ae98317416120ab30b8e5cd462ea254510ecb831c413060cc3107089e9c144e16270b5d87aec2b4e157b04139c94417ca1e450f0485bc4dca209c52e885b9462ba61e333e088788c3f3a179105398565c2f2679e105cb5c94618020c710404828c4106235d10fe6829543b82097caa28c7ce48f2209990fd88322c15161e8b047982bcc2be60b9b05a587b2c543e0a19059e854a4c1c222fca3c8c265c9b2220e1060187ec419161e8b0479857cc3ee60b9b0f658b71a9b230c01063882374144e16270b5d87aec3cf6157b064385d1c104e0983066185f8c789e729104728202410f21dc10f3e87c44186217cd13dc5ca4618020c7105f282b142d8a17b90b78825f4f82216551af059246ea226f110ecb98d842c4e1ebb04138260c198616550bf187aa412f96f11b98888384180647e12f708d2d4132e0c1905d48c1f42b2d73118b1387aec2f7616553688974468fc20996b688c2c442d5217c0ba88c3004188276110acb8548cc6c20a270b5d89dd413320b3d27088765cbdc21e0311de53846198a4fe0bb08c31c4a0221e4504729e784172e5411056285b142de21d9136709f0462ba616fb0453825243f3a1e32aa08c765cc6c20a270b5d8dae413525ee11a5a89512a0234fe10ecb97b84696a1e0305d4830629fc363613bf0c589c3d760c871c5151f86756a5ee0bdf0c26143b0a0b970ecb97b843c061fa91a5a83062fbc3211904a282ea42cca359f051e55786188e1dbb049398d82f3c317c50ad4859946c320c190ed58c0d4543d41e193a285bb2fdc33aff0f7a57b863eba34b51ea29db8617361f9b062d823cc3de60bf3064582e2c3be63f54a970c2d14c5c30a1d0ff850b86171633811b0c5738616f66ce18b5d8289cc6c174e184388274c678e35a70f79828cc171617ab0512896eaa1c309831e905838610021f5d0f6582dac18320a1904fe833041169676184388322c3d364060adb0c7d7418320a1904de8d27aa6c308c1045a58d86130620e0a1b0c20043eba09d3323082b24191e09010f80827742fba227904c78332c159616cb0f658272c2e062687047982bcc3de615f305f9859ac18760c6b0acd87f6c2ed61d9505a98754c116a15d5068982cb414661d330aae59186d38251a1056b5e18613a615450ee88599417720bb30fb18ee8280c3155d0fd885ec43ea234a0a7d0c2e6c3f360c5b047987bcc17e6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc410bcb8769c112e0b570aab8235c10ae1657054b8760c144e16270f138249c2d761ebb0add876ec16f617470ffd8311c2de20d1134fc832a4bdf169f985c28561415ae1d970ab996be414066978af7cc3004163208990b6c857045ab227b8a37cc760c7a417af9be7c94d62b5f31e050ac287a142e921d9705cb8b354cad17cf98600831c4144e16270f138249c2d761ebb0add876ec2f2e1da7044b82d5c2aae08d7042b8595c152e09970acb825ec16f615fb04538569c170e174705e38209c3ff60c470fec8760cfcf20ca90620876442d421f210b7887bc4957169798fae87814170a1e85056b85d249d717e798600831c4f5720c410fc885dc41492164905c4929e42c466fb8a53cc595412fa0c63343c82c64d37217490f0282e142b0a0ad70ecb8b3542ae65879850182d4ad0f31ee90f428226417ca75b93ba891d442c261dc4b7dcc7d7411ba15d30abe9a6e43ed21ffd05cb829cc3c6675b9044c87814170a1585056b85d24ed721d96badcc30042ba616c10ae0824646e3227b8b4dcc7d74163217490f0282e142b0a1e85056b8765c9d730b973b5cddb8459aa157335ac828f2f5730c010b5087c842e314ab98fae82cf43b0608a910e08765c3c0a0b850f428251415ae174905cb855ccbfe22cd5051e8280ccad150b98600831c418ae0cd70f4b82e9c192e165704e190f642e220b1137ec9c4e4da72280129ac8289c2d760abb05bd9a4e2da730c01063882a9c3d4e15bb05dd826ec11f669398620876442de17139bb1c8a834a6b20ce50f728a0043a46172914a15d8e618020c710ae98289c2c4e16bb0f5d82aec16f60c070fa38229c3c0e0c410b7887a64f0721e230f1985ca463b1783986008574cbfb208e50f32827143c667c110fce88f0abfb317290b2c5bf6618020c710a918a834144e16bb055d82dec1a0e0c410b78876443ad23c84a1ecd576419ca2801045385aec2c0e6758aaecd4d64144e16270b5d87aec15760b7b06038341c148e1f4704538569c3c0e57593c6c993642a46675906388574c3cca1ec504e282f642de21e330eb482da4f8221f9d05399c7442e1964d98f4c85ca43cb178d98600983643d3252a90f2c87644557160d98600831c417221791062085bc416527f28abacc2394ceb317290aac51d662d761ebb0b1392d62d6b3090332b452d66114e280129acc760c2d45635984f4959a42fb20865063282e9410720b570b4b87e5c3aae17570ae987ffc79460a970aab8315c19ae17970ed38225c174e0c97046b8215c2cae1f570acb8270c2a46721906518289c2c4e1e27049385aec3d7615bb0edd82aec16f615fb06838291c3e8e17c704538569c3c0e174704d38761c2e4e0c4731cc879942e4a50e90f1985c4469fe3aff0aac58e6618020c712c4c823942dca393d0aac82f24a332179105c885bc418820a0905e089ee2a33308dd05ec826a4b1d20b972d0c82b5cd5321dfd15618d70c543e76e10ecb5aa6618020c71046e8574c18ba16e90bde859f42b421ed3046985c34135a08730bc482172b1330c010638823742ba66b190f62827142de21e330bc887e7417b27c110b86829cc3d42080338e85ac6618020c7105f29a86417b209a9308c85c44162216f1062087a842b4208e93e0882c3411ea16b304f18304c2f0961198aac963a417920b972d0c82b5c3b0a1d973b708d2d4543e0818ad0cc5c0cd5d16a19860091fa418e172198600831c416ca0ce50f728a0042ee608a7065382a9c3d4e0ad70b5d87aec2b760bbb0b818581c110e0a270583826ec3e0e08fb04519cfa417b247e98bc882e442de20c410b888df0ae7d30801060082374135217bd05de8556416220c410fe0823a42e720b97043c92ba43b2e081932b4830a4734541e98600831c42ba61ec504e285bc43c667c110fce989c43d422d44b574c206495d309d3066587b2c11e615f3061d87f6c16a61d53058987c4c14660a6313c95e3a63cfa1ef4ac74c300411d20c410ae18df0aa1d30c710ae982c942e4a16f105bd823ec2d760bbb051387a9c6b720ca2adb4c274c1916098b047982fcc1876083b05a98754c16261f1305198298c45f965698fae8274c16a61d530ab18798c16261f1316fd585a63eba158b05c5823cc3de61ddb0fcd999a2acd317492534599a616a61d530ab187c4c14796a698f7e828f294d3088527545c9a63bc60878a934c5a1c3b760c26a134c200413a64fa92a34828cc2ba23aa2aa34c200413a64da9054e85f8475460a32a434c55743d3608f305cd830ec7d460a3d05e1828ca9f5308712f548274aaf5308010438855743d3608f30fb98562c87520981064882dc2875361a904385f6a63c16162b04c8833629b53087104e982a742d3a0a33061d824ec11e60bf30fc585e2c48bd61a98ac58792cfd53158905b857aa6153a169d141053aa610ae66a8bb54c7ec42ea21e78b354c2d5cf15146a9854487672f55308010fb9858ac13021da90fac54aa618e20a270b1385aec3d760b7b06038781c2de21e990f6282562f1531797044b9c2a2d15329fb3510522a62d8a3842b854d78a43d4a1da50aab97ca2fe531ec50aac57ca65e1e08d7339453ca63c0e1ebb0b1398d82ce532d611b0c8ce641876163b0f1d823cc3de615f30ea5825ac3f362a1f050c830643b4e65298fae8cf1cc2527129051e983842a51712984008d8cc3eb9612984008a71418523212af14c5a5ccc516e2984e996f242b3a21930b32598a618ae1fff2ce487d5ab4531f9b150f8cf1a94530c8b066598b22a4533aeb12c9970a47e2637eaae14c21c43eba094519e385f243de60a1905c58552c2f56159b0b1d8332c159636192de4823cc15e60b7105cd85cac143a0a3d3c3085572b7930871064485a2413125da10aae58f261002087104e98322416e21df10fa88557413020bb3059887672b3931da728e45a726854232a6a4e4c342c19163e78a8e4c21c413a67cc90af6877b4141e173f0aae87a6c2b3608f30f7987dcc1736168b0b658a87cc5930c19396082862f99315d321b085dccf7e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacd0aae854b42f196cb584008776c3fb608f30af987dcc3d960a19060c858a447dd70b5840087d7413a60ba90ed4828f417361f9b062d823cc3de60bf305758336c3bb608eb0ef982d4c176a098106148330416821ee30b0e854cc2ee96535843088b0a8a6b09d30fff85f2c2fd61f1b0f4d82d6c3bb654d50b4682d4c3aa615b30bae874cc2a3a32270ba185f2481016a358fae8274c17360c3b2b0a588d613a61f730b79823cc3de61dab0f8d87a6c3bb6163b05a98754c14c609630519916842b66155ca01ac7e6c6c3e33c6afead33543eba73d514fd9a88472a60a19051e85f24d7ab0b9b04798ba4ae7ab361f0b0182e6c2f361f9b062d8878c11e60af30f7982fcc19161f1b0f4d82a6c1716163b0ef987ec42f625d1531e488e7addab1fff0ba493354d9aa361f05cd87e6c11e61ef3064585fac3d3654d505c585a346542175cb66ada2a4504d4cd586818964cd39154d58fff85fac3d363d34bc6ac30043ff208050f5082ba2e1ab2a6304c554356a1720c57332a5035610e21fb117429c902deab08710f4487672eeab087104e9828cc3a6646a90aae56d5613a61ddb0bed9505411e61ef3061d8566cc2a95d5584e98776c2fb64a152a0a823cc3de60a2506128326c1876159b0ece98556d92a0a32a0aadc454822a0b533b2a8754a9cab157321ca5d9562e264054ab2ac9d3c2ba5665585d391956a52a1e96bd2ac599467321dab0bd59c95611e61ef30ac585a2c7ea97c5585019a252b8ab1f5d04e98337412260a331913830ec2c76093b047987bcc17e60c8b0b798b61280ab1f5d04e988bf42d7a0a630519830ec147608f305798322c12d615db0bd8822d43e5a1592a1cac274cca2a2cd505018754c16a6419504898798c14660c3b0b1d823cc3de60c8b0b798fd52832b1f5d04e98562c1716178b047987bcc17e61ddb0fcd824ec3aa60b53394ac798cec295295864b9e252c52b20e10b1387aec190e6494b64ac24742ab94c958b61922a2e92b21e304818ff8ac92b08a90bf1829e2f12b461506618595ad12b09033d0a8878c1736179b0fcd8316c11e60af30f7982fcc19161dab0f8d87a6c15360b8b0b1d877cc2f621fb12e8a98f242cc95d1584e985d14168a0a330a8e93022ca2b1f5d3b708b354f42a6915851e8558c16a57115841d9785417e6098aa08ac5cc4b6d217b0af0ace59c494d6e158bb987e0c11a576158ab19585614660913051e5185619ae6014bd0ac7d7412060a03051e528562fb654150f7982d24522142158be2995a4c2d217db1ca087bcc5221541584388776c2fb608f30f798562c2f56394115c0540566b4a6568b00ac574cc20a5845237c9fd142f2e1da7044b82d5c2aae08d7042b8595c152e099734fc9d29492ca0bc50f329b294d9ca61e50f11967943c661d8313d356796163a08dd29ac8589c2cfa3d50b0f2c300411ba15d315069bd14144e162704e085aec3d760c410fa38229c134e0aa10b86831cc3c660b1d0b3e85acad9cb0c01063890394541a6f450513827042d760c4105bd87d1c154227c30b785039618e208dd0ae98548c3c4615970fec94d643b06162713d3859f411521ebb1140878cc3b2e09a70b78825142d6615250e8e85d24172e1e5706828b9dcb2094965b3329b29418e208dd3bd28a834124e1dbb06238b5643cfa46c4b332c300418e208dd0ae99b294ef4a2a0d37a28289c2c4e092704e085aec3d761dbb062082dec3e8e08a70f3d8311c154216f10f8885c343f3a17890f1982f94156678e8bbd2c30043eba08dd0ae98770c2a461e230acb87f64a6b21d8305138589c3c4e092713d382cf419521e7d0b3e822a42d761ebb0add876ec3c66228106208765c2df61e7b04d387fec188e1fc104a2887042e9208a11b5c85c14edc20b97051e85f1414d27824b652d4d643b062c42ba52c26a4cf8a1dc30a918588c3c4617970ed38225c16ae1557046b8215c2cae0a9704cb8565c3fb24b2529ac8760c3c4e32e1396252c96180208dd0ae9878642d4627a705138589c124e1e33114085aec3d761dbb0b7d857ec2f0e1e7b04d38311c11522faf0654879f42cfa1d9705cb87ba4128a09050be287f043d4278250f32822942d661f090e8e9f6a43cae08f3064585d243da21fb0bc12c31c4af8a16f10f8887c242dea7da90f06823cc12920c8b0aa48ce646fad57c596ac8a2e2cf8b0c01063882374541a1d8305138589c3c4e09270b5d87aec2b761dbb0b2b82dec2bf617870fa38229c3cf61ffb06239cb145f5e0ca90f3e831043ad215a10b869b914d58a2d592362c7bd418120d0905f25ab1618e27cc50b785cb1618020899065099d1418817cc58600831c411ba15d317d7858f419521e7d0f7487c444f7215a10b8687e742f1237190f195fd16168e47590ba35bd16541a1d830f138cb843e316745860085a8c144e16270f138249c2d761ebb0add876ec16f615fb06038341c148e1f4704538569c2e8e08270ffd8311c2d320b19044c857042d82664513dc5b91618e215d306398792411496645846e8574c2c7a097d0459878cc3c467c450b92874943dd17c4586388b5643bb216f10f7487e742e1a0a730629858d2b08b0c010b3982d9419ca1ee50bb98a004114e0ca7055385aec3d7615bb0bcb8769c112e0b570aab8235c10ae1657054b8265c15ae0bfb044382d1c3f8e0a270efd8261c138e09bb0f838331c541a1d830a918588c2b2e0b3d0fec9ec142b02165506549b01412fa0b19044c87834141a0c630f7485d243d8277510ff682a14ee0a1d970b0987ee43cae1f8d0afc877e46b0a30e3043685574140609570b4e8929c16a577058fae9db8459aa5879051e5ec1618020c411a218300411520b390ecb825143e0a55050b0c822842ff24504aa82c87045f5e450585cb85f14b20b17490b328ce642f562b911beb58416180244050f728a004114e0aa70b5d856ec2cae0bfb05a38289c13762a0d0ec182434d80a0c410b5087c843e316c05860085954195216f50b6082262880b0c01063891be4f5f2152305c885e44541a) (ReplayFast.packedGroup 6 0x152b0f958e262c6bb3425060050d763e721d5728ae575765afe321f0bae82d7411e63de4b2aec2db48fc1455d840087d74543e3945050c8842c1831515dbd0e8325c98ba525d04f482c142f2e1da7044b82d5c2aae08d7052b8f28c2e920b6d2d4e549763d2e093912f3509767162355f2e2ec7a6ce4aa159aa62ec5d242e0a519d046b8769c90ba1e9705d38ecda90bb09e90bcb82d5c79466f9d044b8555cb5396f9d8b368555c132e095718b3830042aca0a3928408a464172e08530b698749c3e4e16bb0edd857ec556a0a7b0aa38e34419422bb505b087f5410aa16b4a8cec2e844f6e17d9049c85e5c3b4e08970f4b82d5c2aae08d7156896a7610e2431d05d09dc744f6e5081360e8215c152e09450be48b2c467321f730b79827cc2f8a0c25047987bcc2be60b2b05c5874ac16e21d39046887ae2ee3b1e61052b55c763d4a1da516b08ce641876093b047982fcc1916631d8bc58fd52863b0a97040087d7462ce5081360e8215c128a17c91d5a9db84696a275705f482864147a1da90f9e89fbc3ab2331919cc82b441301661d8f868c1fc777d7a1d8f1c8e07ab43b0c01046e858543c2a172f0b5a87f8c2a8e2cd10f695b0763c720996a60ec2cf46945741d8ec68595aa83b093d046e5907611ba15d30bd182ebc784634d10f695c07611ba15d30b21830fc12de172304298789cf48216d2abf6daad4af020c8d0f8699aa2b7db0c250b4e94fb46586155ca9f6c20042d3a155d04cd82bcc3c3615cd0f4a826043e6257a8a2f6c7f8c3da634d1053c5a7b610021fb119da85ec2a3db08710645876ac70e97eed8b7e87b52bddb175d05ae858747c2176ed843891db419160a8b0b45823cc15e61ef30f258206c18760b4b0f0d874ec2f5660ed10c182b343d9a54410b4a87a543da20b7118319b8a42a5160ed84388274c153a169d051982dc45fc20cd1043a857328edb08710fd885ec419a234a0a5b6c7d145fc21e750ff858db6180208dd25fa87c34151a088d287a98d34e69a1ef305c5820ac2f5608eb0b4d8566c2c760b3b05da91d341806361f0b018340c1736179b062d89e4c11e60af305f98342c19161ddb0f358576c3be615530f099eeb42c2a1e15048a8547c163e08710fd885ec42c6263c90b32857c416e239670b8f87db42f5a28230b5a5eeb62d2e1d570fcb82004180208710638962b42bc21de105f085b9c3bce097f1faa87ec42f6263c90b32857c416e249c91cb38222411821d4105f385b5414fe0c7f0fb6877543afe157f0f3f82dfc2ffe177f05ff87dfc3bfe08ff0aff833fc13fe0aff0b7f87bfc3f2a167eac56c300418e2692d0aa88754416a215370f9b8200410e23f550fd885ec417ae63c90b32857c416e249c91cb3824c43e820cb70feb82fa43eda1dd50bd685a14135215c7060282eec2b0d692d84388274c566e0cd70bab8295c3cae6c4d26e6827942aca1f650572878e4132e630d317a8255c2c3a1e1d0b3a829d414660b711d0082c4c3e121d9705cb960b4148253a0ac16c3004bf9a16bb055d87a1c18820cb1065082812bf9b0c710b3d833ec11224bcd04dd856ec3ef616f10be88cf12979b0c010620832c419421fb1050285d4449060986a6e6c300410e2450d1faa87ec42f622d670ba8858c4c79216650f22857c416e249c91cb3824c41482676104ab8564c172e0c410ff687db43d6616850650973342d7644ccae66c229c64aa2801128a8230c46a21626a266c2374158e0a2727a68329c3d760987050282d942d461fbd043e858b29e9b15d31400878cc118616a2a3a6c2d4cd96a6a21050c9c2d41831734d8fcd85f6ca7e9634d84008274c3ffe081d29148d87c2c060d0305cd85e6c3f36085b062d89e4c11e60af30f79857cc17e61d4b0ed58586c3d361ddb0a9d878ac11b615db05c58772c2c760a1b0ef9855742aa662f5267a5b13610e2698d04f287d943c720a5704cb900d43de60b8b0acd858ec167662f50f0e8207476a20b710f2b98c34538e09571b0f87db41736215104798591c3c8e0c8b27d087ec42d761ebb052085d4416f61e7b057d822446789698d852b964341482418d2d868795a831b080104e987ffc103a26871b0f8580c1a060b9b0bcd87e6c18b62793047982bcc3de60bf30ea5876ac2c361e9b0eed854ec3c560a9b046d82e2c3b96163b0ef9855742aa662f504c0856cc19321da9041182fa43eb232330a969bd52b61b0c4d307a8255cc61a099931fa58c3610e209d33f068265aba1b0b7b047d85aec17760a270f53894528a1b09bb1d228f482b21b087104e9970343cae60f504ab98fd4fc1b40350f7982e2c2b36163b059d98bd42c3a1e1d1da8828cc16e20d1314e38554c6c3e30350eed5703610020c01040e89a1c6c3e0b9b0fcd8216c18b608f30f79857cc17e6161b0f4d8776c2a76163b050d877cc2aa662f5295a8265c130272f512e352fd6712a30a529facd87c16a563f58fff9c45416a615531b0f8580c1a260b9b0bcd87e6c18b608f3057987bcc17e60c8b0f4d8242c3c560a9b046d82e2c3b961df30fd885ec472ce0823064c98f24413d72f584dd8e914742962f584e9976d4956a155d2d3a8554a99eb0c990ad994ad4104609811c7f876a42b260be90a968c8caa1eb0c61207a583d63eda38d8a07ac20043eba09d3353a8d87c16a61ddb05ed85f6c3fb63895047982bcc3de615f30fb98562c3c9615cb0b15824ac10361d1b0fad830ec1696172b0e9d8566c3d960981051083084104216210bf494ed4dd6a155d051e9d6d4956a5a7591518c1ead4eb080104e987ffc1736179b0fcd8316c614a08f3057987bcc17e61e9b0eed854ec12961e2b046d82e2c3b96163b0ef982d4c2aa609810b01877a41842082129da85574bb6a15b3064c8208c3eb153b58438829743c3a3b513f54576d613a6155d255a88f02eb6b1f5d064c854a445627aa919008329411fa1d392a0a856e4baaa1dd12f5ac2e342d596eb58fae87ffc19ba0829064c88ac4f5520a2504115aad6151a29fea55ac5d1416861f32a95ac20743d2a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x804b071c2a3414ad40e3b5108be1afec7080104388322c19960cdb0eed87ec42f6241630b018d87c1a06179b062d9db8415e60bf30465877ccc792166528f685d1416e249c90f71824c43c621f4105f498db412d141638fae8286416a61ebd0b5c8ba4aecc708710fae8274c3ba6161d0ba28c0442aba1665051e8262489454263847987bcc2b160c3b0acd8c1fae8c7080104e98e2c43d36099b0acd823cc15e61ef304458562c2cd61deb061d82c2c18d616eb056d85a2c7eaa1fb12fbe99c8c79f20a010408823046d0635830fba85874146645c30489826cc13aa1ff4bcd1ce2c4b3471e9b04cd8566c5afe08f3057987bcc18761fcb056d874ecd5460cdd0ea1832f450c274a3062c5aa8e3eba0a3d0b7182df43afa5ca30b0e92ad2b94709d3051987a747d4574a385aa82044130164a39a3a828f2894717130ece5e28e2e2a1d430eba5a28e2ac61e63351a5c28e1876159b21ee5828e2c3a7f22a051c7a742f657f2385a18798c3e656f2384008260479f25723861082ec2ce471d4305a19a8d48b855b23840082adc141e1f1f1d2f8317c3d360a610fd088262da4708572691c2004152e0b57046b8295c2cae0a610fd09248e130271238fb985bcc11e61ef30f4d82e2c2c76307ea711c2a1415ad762394a29f08c15ae230305ab99b0c14ad6a238f4d8566c11e61ef30ac585a2c5acd7c238eed85f6c107608f30f7982fcc2b16159b04c59970c654255c2a411c7c7ce385702393ba89b043e456023865385a9c3d761dbb05838281c617177c38b6289d42af87080104388332c2d961ecb047987bcc2be6158b0acd87a2c74be65c32ae187ec418a232a0aae1ca51416b965c394a285d728b871f5d0ea98554c46061f3d0f715c70e156e0a0f049f85cfc197e3a5f062f8e0d42ebd76c3964183002ad874c7d22fe59b0e782a1656a361c79a419b17ac38ffd856ec3c4e517ca561c2f8cb0861557206158b0e1916168b047987bcc1876159b31ee5d30e2ba61729056182c643ff615bb0f1387c8c2a461e231ddc8c10a81871da7042b82a5c112e0b57046b9f50c114e27191bd385aec11da0a5705fd8255c163208a928a15f50e17c6654336a1c2bb46df238612d6e98b72ca870a572f2187c641632464304548255ca2871d972a7e931f42e0a45fcaf21c201c3b761f2704698214cbb060956a321c300411da2c4104298b8843a4e1f270b5d876ec2e0e1e87040382c64138208a9062082ce411420c04ac21c31b43da61f270edd8201c3e3236f920be5fe0e180215d3044c82fec2ff608070b5d87aec3b760abb041387c9c188208d30f2a85e4c4c02097caec1c2004a1060ba1053087e8413021f730b79823cc3de61e9b05c5858eccc3a37971ae085aec2bf61f470a93894543c4e15bb0ffd85c9c3e325bdd3c418300411ba15d30b1e82f8c3dd208d30ad085a8414a61fb32d685e20e5f5e08990ffd856ece1071e27128a5420e18020c5d2a7e9600c98fa45fd24be95bf43fc60b97280185da411527203044c9780cdc2a1d27059385aec3d760abb04638321c2d8e0bc7041383104109a30550f2a87f44145a597d04be8230c3e395e038ae985e4c3bf21e330b628230c10f216870edd88a0c184e097cb901c300417f617fb040385aec3d761dbb055d8321c3e4e0c41046987f4472f158038f8682a34191a50b9232a5400e98fa497d22fe95bf43fc60b973dfe87c9c3b760807045482c62f7fb15d30f69822a411a60b190bc985fec3c661ebb0b628230c104e09a704be877344ea145fd840089a3473fa17b10fd897df41662158b04c0823cc11821e9b0b9a85cb416b956fd8b828765acdfb1f5d064e8555416ba1e9b0acd823cc3de6081b0e8d875ac50c20b8d2d2082df4196954fd8f52876943f4a0c6516b08ce641876093b047982fcc19167f7d8bc597df62f62427d0fd853df610021e730f52876943f4a0c6516b08ce6418760a3b047982bcc19161e9b04a58debc58421531195882ec41522797d8f2082602b2fb0cc318815a5f62f8a3398a4bec34142e6217b0a8bec548c7061617d8a918c66282fb0b6d052b5f9f64cb2281116208d10417f5767d8ff08ece2acfb154305b187cca8cfb17131c8a5e9f68b421ee304a95a9f63ab20a98a53ec7af4d4d1727d860882d143fe1627d855e9f50284fb080104388e59c464e0b70a63ec322c2d16547d847987bcc2b164580bc3ecfce412d1587d8400990f46c32339931de823cc19160b2b0ed597af42cca0ad116b082604147617a9057982fa4504a0aab045c8f07ac77b08010655830ec5ac27a550b3282eac2f560af30f7985cac2d165ebd056887ac4130217a905f4822e419f15ebd8400856c43a620981061482fa42ef21eb8bd5ec20043eba158b0ec582e2c11e60af30f798322c19960b2b055585bcc2a566f3d18fc8d38c69461f7d05be830a413021d310ad8822e43df15f3da91e891e2de7b1f5d050c8306461ae0a292c1e51cf610e209d30be2856a45232643d060c855143a8a0ccb04798562c2b96162b0655830ec16e20c990519824c42eb209b304fc544f62a4609d8b09ec274cf47a175d05ae830744a063e1104798f0443b563e20bd1ec7a946f095a3d8ae985b147202603cb91ec5e4c3ff1523d8600827042d821558be1ec581c3c0e16bb0f5d8229c164e2c40b21ecd864673230d6bc1ec214cf1a9583d8ef987ea417e60c5b051e540f62b820c40b01ec31c42ba60be5056285b1476694fdd855d826ec5c4216bb0add8d3043dbd5bdd860087c6411321d691eb054f762cfa1ed2b1eecb58487bb09d30bae8885416b96ddd8ed3820042b1a179705ab8555c11ae0857054b8295c16da1fa10530826043ee616f3047987bcc3d360b8b0b1d998728dbb1f8f0f30823bab5bb08dd1dc087c9c3b76080718e058b76180230911dc082c9c3e4e1ebb0edd87e5417c608270403825f46f823d60a46ec30042d823074a86ec7bec3f0e3a60a06ec755c3f2e25e6afaec2db4debb1f5d05469aad45f7e0c65150f88e345afe0a3d0b8a8fc0ae6bb) (ReplayFast.packedGroup 6 0x2cd8bee5d3b2c18015dcb860088f8441c216270f1387aec2b760827063d9072c17021f811d4882d84682141cb86008c73c8d9664cb2765c2e54404631a104e0965f28d971dd50bca85ad2b59716470f238251c2d761ebb0add8b14285971dd51b2885ad2b99720e111f08b364673e35d13265c55b42cda1edebc65cdcdc6bde23aeb465c2feccba61ffab865c3004172a1eb50bea8cd84188217c1066187f3412f9574b857690372ce97246f23a5c8f8441c21e270add87fec4382286f044c58d2ebb16678105cd82604717e08f30665821ac3d3623bea2a5da52c566d794b8ac5830ec67bd694bb7259052c2dee1f0f0f479092a82971f97066b85d5cf8956e4b8bec824e42aae564b842b82a5c16ae17972bc087a5ad4971f9721255292e2ae60a8523c59d82cd895424b8b4b9f12e2aae5c4b8eab9ae2ad8971f5d04e982a14872a2cc2b225c20043eba7b8b2bc582ad4196a1ef30baa87d542de61f9b1eaf57e2e2eba0b5d060e828749f51578b85c58566cc301478b854298e2af717096b2a3e875aad717085725c5c325cfb15738b8b798d0048701638b8ab98f70cf4297d8b8bcb9662abb1708010fae82ad4196a0c95044a8260411aa0a3cacc5dba2c2ce61773271182d5c7b860a972d459ca2abd171ed124055ba2ef6160a9705ab9aa2c9c4629451ee196a2ef42a0ad6b545dca2c2e0a628ab945c2b5c9caa628b8fae8274c528a0ad7054282a5c16ae7c23134682d4cdc161d5316fe831342d161e8b0f79857cc2b360b6b0bae82d74156a1d330ad985af4644d7b0b8b2990bcce6160ba73fe95cc2e3f060b8505ab9782c3f6a6e0b0b82834143b2e0b971ddf8317441c21e270add8771c2e4e3ab70b768214c2fc608d2af05d582cdc171e57054b9d82ee016740aab05c7d743f4a16570f2b82a5c162a2fbf1a298b5fc718217352b7987a6ab81708710ac58cc046f31740b9ac2881143f6238c10bae85b443e9a7e40a405c7ec4e0170c8b0b45823cc3de60c3b0acd8b58456054ff3a5f98968aefe7158b0bc5823cc17e61e9b049d8b58416b94bf384388322c151608f305798562c10361e1b05b885e34a88155f3843887b443f620c8b0545823cc15e6158b040d8786c16e2178d138057bce2eba268d2e2e53bce2e0a0d050a9755bce11e6177d040d828f42e7a1f3d1d529b9042aaa2182b179cf7843ff542f3862682e9cf7a67fd304f482e1416ae0a97062b95cccbce61fa50b82834143b2e0b970ff192b0c2ed2156926b99034c3f6a5d73337e8255c11da4fdd1dc08bebc164e0cc3052a87aec4f015d739ddf8330cc0294d738662874a4e40608993b6187f443cf20887054385aec2b760c07048387a6491b95e73bed9959cc12ae54fd2b61559ce3c5a08ed10e893f74f87a3b810e9382c9c2e4e1f27132c85aec3d7615bb0edd8301c3d8e08a70ad38321c2d8e09a704238201cc2fa1e9939d98595ce246493316b095c7418761d97047987f8c198a0c8b18119bccae7675cb30ecb95c744d1a4c32bed9d4acc3ce609730f5287694a9fa571d38e98255c3b2e08ed10e88eadc9fba1d27059385c9c3e4e16bb0f5d856ec3b761ec704538569c190e09a704238201cb96552b3ab619fd4c12ae098d2f20572ce18020c710ae987f8c70de4c950f1982e4c9e666f330fe885f44188216f10550822842f3a1facb799c22a43cf14f33847287994b4795733863282e944d1a0b572b618255c11da40dd27ee9f0f477021d27059385aec3d760c0704538321c2d8e09a7249982634fea54933932c985f43d324c330b2b968cc2b365c5d0f798765c2d161fe30662874a4ed515a338ae985d74bdda1fed161087acc3c6615e30f61827142d654c3386008270c17c660330ecb971742eba1fed13e283104194274c2b019c33143a521658bfe9c7a5c110a62c1063282a5ce7a60b571ee18a87af7a70c030fc187a5c152e73d3844290f4c16ae5780a1e9c30e410723ca30acb8c1f4420575d38e9385c9ccba716bb0add8229c3c4e5654b4e9c2c9c49a21e78b8e9c265c152e16570fae8274c16ae0a3319cc953f45f7e0c3b051d878ec127608f30579857cc17e60d0b0645825ac15d61e9b190f82a6c19d6178b0bd8827d4176a6693040082604a7421e3122205034e11ae7f53b38987814174a0aa504d287e5cf6a56753853087e8413017b53860082374b4a608c904e48572418ce16d7057b827dc3c1e170f0efb855dc17ee1705068282214c6260a8d0bbb825dc5f7e71230ff187e0ca8a60b1932c98201c5fd21dbb0f939b852b4a7609322498295c112e1705068282214192e1da70aab8315c174e4452aa29c2004f3461f5ca229c7a5c3f0608570bcb8595c152e0b5704cb8765c172e2fbf389187f8c818617692dc98255cb9266592adc9c300411da0853066989c645c4208a905939fe0c18821ebb114198d744f0165938fae8be9444ca2d7f0f4d8266c2b3608f3057987bcc3ed6081b0b7582ed4171a4a933349c20443e2a78a30b9a9aa4e2efa0a3ca549c20043eba0981292087d5416fa2860ae49c20043eba66fd1c588573c101e59a2a249c7c3414ae0a8d06468747c13ce6359232a5824e112e0a57378982a342cad6f13ab8985e5c3b4e6d22ab89c5f9cb6456713844b8555c16ae1da70b2b85e5c86260a573189c2a34da454313854b9744afa270c3905f45744e10021f5d3c8987f94102a091f054694b02f2270997052b82a34deba56c317df89a34baba0c030b4b82e9c3f2e0c97062b87a5c12ae69f904768d74477022e210e9382c9c3e4e16bb0f5d876ec1a0e17070f438229c190e09a704039eb8c3b2e1fe31c379078c11e6158b061d8c1fc1336159b0ecd82bcc3de60bf3042587f2c15b61d3b0b4587eac3f6217b10ba89478c2b2e1fd91b588eeec2cca09310f2282e5c3cf22faf20615478e2a463ec50f915078e2ba61e9b0bae97bb43fda2c210f59878cc118677c2bd71c274c3e7209452e2e82ce42eba0b5d2f768b0847bca0bb304799e95419161fd90bd88df5c2b2e163105cb8249410a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53fb20038754c2aa6414122e187cf42a661e1d051e9bc8c8cfa16410aa082ed42ee94007840087d7413a60d130b899576c14660a3d05a9858742a8608bd0fba85904de4553fb8fae8274c86764141068985c4c14660a3d0b0e87514602145fb8fae8274c3e1a088d237c983d412ae507b0ecb935ec11260d130b89953ec11e60b9b061d9a28c147a0a330aa187514484a1d3b059d82bcc3de60bdb39ae832f416a554fb8fff8202c19161f8b0f4d8796c3bb6153b219d93dec2c3a1e630ea28c044d6d54f7b84008274c80f60a3327d485a941476155d05798b084129615310ac482ec410421e4104b0535ee10e21f5d0fff9ceeca77615530ab18798c937616a5343d823cc10160c8b0fc587a6c3cb6433b064193ea43afa177d0aae9f1ec16e22c210ec585ecc15e60cbabe3dc20042a621ead05d885c6c3c821ef304b08552c10421588b43dc7d7417366a932b1d541ee2b0a607b9c778f7ba80f71f5d04e9926ece7760d130b89828cc1876163b047987bcc3bb61f9b348a5ceee3aa653bb8eed82f6c3fb6083b047982bcc2be60bf3040d8212c1416098b05c690cec828149bb840087d7413a674bb0ac58762c1716178b047982bcc3de60bf304058322c3f161e6b058d8306c1276433b05c6828cc9f520d13389d822b2e9770801043887d7413a6753b0519830ec1476163b047982bcc3de6080b064587e2c3cd60b1b060d82e3486760b7127d4854c498820cad05be858843da9433b84008234417622f35061082582ea7708010fae8344c153a513b0479859acac76713b8b10990eaa277080104388322c3f16463b0f208bcd454fa0bb0ab1dc206c171a2480a31dc200410e2080b0645876ac3d361ddb04b0855742aa60c210f0e82ec416e20ab91c02590ee2efa1ed4a21dcc28c2f2e0857054b8555c16ae1e97301dc769c112e0ad71c288235c93b60ba1165887dcc2de61df3047987bcc17e61ddb0b1d8316c6c3e0b530ea99576c12ae75db8fb69f56aabb71f5d04e98344c2e260a330531828f293b762db0f8696b6c12ae5edb376d8d87abdb74e1b376dc2e6c3f360c5b047987bcc17e60c8b396d56b6e2b066adb9cf092b6e3f2a5b6ab96dc2e2c3be67d9ab16dce1447b8657c33e1182b5c11ae165733ad8d87c97ea1d970ac69c26c79460cc537ad87ec42ea215831f1688802deb70c8b213185a2aeeb71f5d394a8274aceb776e122cd51d6e100217a106308769c112e08d724918595ac6b7168b3ecd50d6e677216b4beadc560c71b15d5b8fff82a142f7d4d5b84e985d7467820b5cb2adca004114e16bb05fd8e1bad2b72b3714008229c2d7616470ac187e542b1a16b4b72dc3004106a0c410b098b4c2ccb763590ba794352f4b73ba705bd5696e10021f5d0f52876945ac2361919cc830ec2c761e3b047987bcc2be61d4b04b587e6cb452455d150f82864183265290f2e9de6c19821629368087cd2ef3708010fae826042a520b2104de87cd2d737523d062052e6eaa120b70b9cdc229c2d760a2704c188802fb37166d2fbe5766e3d32799b14cc82e6c179208f3260e5166e6c3e5f1abccdc7d74144e16bb060387a645332619b85e48fce444057e9b863882f943d8a16f10bc8907a417b1669b84388776c107608f305f987dcc2b16098b344d85ec2853709451d5a85f24f4aa0a3d05f487f143af27abd0f9e9190416e1689b84989a7b416e1709b8fae8286418321ebd35ea98baabe371f5d04e98b354edc21d5305a98558c3cc60a3d0f7e8244c7b2a0a32a98dc7d741126497d0b988554c191615630479828f410361d1b0bbe82e346441691b84388274c2b16092b061d82dc43a727b6b05195b86e18725fd4a70dc7d7413a6711505a98754c2e260d13051e8298c14660c3b0b1d824ec11e61ef305f98322c2de67f7caa0dc7d74197a27ef353e82fa2b0370871117785a7419160a8b047982bcc2b16084b05b883344e4f977eb84768217aafd71f0d3df5878d48a957beb8ac68295ab7d76a231ac287ec4e8c615850f2b85d44132e0cc50e948a10c5cc2089905fd85aec114e49eb14009eb0a93d70abb17308e1bc15863042a0f5dd07414ad7eeb847987bcc3d360b8b0b1d8cf7aadd71f5d17df9c48c5afe175d05ae8f79411e6096b1f3f58bae3eba0b53253e8754ab9d71f5d0b4a87cf4159974eb984a8b34aa9d70801043887d7413a61fff05198344c2aa609630641833543afa1ead0ffa8fa8c3c420889051287a428ed70ced23655edae3cc64640adb5c7db462216b6b864182d4a96d70c8d31ac5cdae5cc21e8523a58a004114e16bb05fd822645f5e21c0aab5c54c472ce169d06458b7041959696b843887d7413a60a710668828749fe61fb10aae8322c1516168b0ece82ecc11e60af30f798774c10360adb0bd58df842cca47ab0aa285af415c5746b8fae8274c3ee616f30ef9823cc3de60bf30eed858ec18b6361f05a98754c12c616632b0a5deae12c60a3cabd5c3344a5c167ab8ece855728f570cd1050e87ec4e88216cca5d5c2a5c10ae53ab856b855cc2f2e0b57044b8235c132e50810f4b9e6ac596278aabcd5c7dcc19e616f30ef9823cc15e61ef305f9876ac3d361ddb0a9d82a6c2c760c5b1b0f8754ca5561fb5311a827d48a6952ab8fae8274c2cae712304469d98c146609131101552ae172a1dd52d6585ad2f15740350f7982e2c2f56169b0acd858ecbe5609f5376a57cae13a61fb5183f98db4111a7f63047987dcc1736361f20718298c146674e105128a71afa57093905c297902da570ae52c9582d82ea57159704cb82d5c172e29190ecb564ae41220a7ab495ceadc3fc669d2b895d18acec561dd50bca978aafc57156d0ef3578ae859616b5057288f82ec573a912e15859b417cd462b9f288b3642c8e1e4704a388f842d761ebb0add87d9458a15c2bba159732c170a5dcaba15c2b94b056402b1b288c244c995582b855d826ec70c216bb0add8d304c995402b956885e54180242cb0b5a9932c2faa0c41066182f8c13821ed304be82c9c3d760826b1e5c31b4bb96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e370b4b8765c3cae1fe31c309091c61221d27059385aec3d7608c70b638f704dc6e1e2d042687e54180216b5061685f545cf16e37bb1b8255a9c6f5a1d058f5d8de3f2a7656ab1bc31346b0a65d70bc18765c18ae169704ab8d944756e1d270b5d8231c3d8e1f8d23b5830042cae081d0eea90b2c42a2155d062a8c684113a08a105d65ff5e18da67d704429695c8fae4e5729eb59f5e3e7253d6a3ebc8114a9fa4bd73bf587e7a97af0ced057687b7aa7af08852d2b8295c19da0aed0f2b88114cbae0956aaebc2bb43cad65d784388274c3ffe3913160f8fbbc89ae5f8b11778322c2d1608f30f798562c3c961f4b0495832ac18761feb0a9c85a34193a58d70aae85cc4143a0c1d2ed082dc4146616890b49893ba89af081d2c0d85572b1af08010438832742aba0a1d05b896f242a6233052e05826043f92787d3e8959d5e783e34671a7182a644fdd6b578ec6891ba96af09730f5287694f19563578f988562286af0ad50b905f55e3d4a2d611b0c830ec2c761e3b1e5a8286411e61ef30af98d38c2f960b2b0a9582f2c75f238b70e9c5b95e13a22f34a72bc235c8cad7657adb590b2cccaf0ae51cf05195ee18e4a57159b5695e3c6a0b6d2bf65295e802e15e50ab282b9414721e392a2b87c34f7d60b6d37255515e180208dd3a0b878d4ec2e7b9732cb858543c2a0b9f0b67830bce1ce29190636859b418de16b5286385c7af72f0871060185e0c125e1fcf141391cf4128a17c919e38d8643de60c2505c592e6acb2f08dd0ae99ba5ca92e1e430adf8773c2c5e29192c0b831b42cda701cb74bc23742ba617a30fd18218c3a7a087f0be7878bc11a629192c0b8749c3ade166d0b5d858fc2bf61e873c1e5525ef12e38512c0b87f3af12f68972c0b9b072d12f0c010636859b4de2e1d810bc09f8acf62e0be6b78bc82e418026b1705c087e04196e7b1798489b4ac42a16b178600831c42ba6435d0b22820bc159e1eef148c821bc10a616d30e9387c9c2d761dbb055d857ec3d0e15473c1e87fe455a21fd50650940f42d6976178600823742b921dc90ac7855dc3aee1783148c9605c3eee0c6d0b368bfa43ff238250b695d05e18ae78170efb995742aed7817a40b8295ab02f34b513ab9379a902f0b6d2fae9b92c191a7cc8a00bc7e5c2eae6fe6aff3d3f9c3cbd6fe7866b99f9a9fcf0b6d2fae9139caf0167e78eab91f9eb7ce7be78bb982b5ab7cf53e739f385e0c15ad73e7a1f38295aa7cf0ad70b4b9539a87cf0b6d2fae9092cafd64b6aa6f3c7d74128a17c91e5a9e954a3ce0a193eb38d38a93cf081d2c7397bcaa3cf08712c3e9eaf43f8a0b7104689739c17d20ccb056585b2c3d9608f3057987bcc2be6092b0b9585eac3d163e04ae73c75e43ef21eb91902856c2a9cf0ba7064b9a39a89cf1f0d25b55e39e2a8a62e0ac73dd09c13a568e7862b90d9a91cf088d212e5c39e128a17c90fae9db84696a27571d5a9e95464fa0a190f9e9506c2b961dcb047987bcc191616f31beb9cd7286cf42a72eb35f59e3e7a4a66aeb3c27d4af4e7cc71cf092b1c3c6a696706369099c41716967bb708d2d44eae74c7313395f1cd84e1ecf3fd382d7c128a17c904bc8c18c11c67a55050c9299ee6ba541b0f798772ac4cf0aed2133d03746522096504c29d4ac1802152313ac8289c2d7615fb068389dd450a638790ae08e08c2dd17fa7843887d7414de1ecf214d9bcf2af4f1fb504c68e784958e20e10f1a98f2c144e16273b708d2d44eae16bb0f5d8301c1a0e08270b4c9a69c15da7dcb15735a69e3ffe6ea70f6887ec42d16700b0f7987fac2d196ea78fae8273c128a17c91e5a9f44cf4aa0a3d04d482f144fde513d0eac828ba854f0c0106388574cf98e72f53563878d413ea67c731139e96c677209c315c18289c2c4e09270b5d87aec3b7615fb06038341c114e15a70f038209c188e63cb3b708d2d4a44e4e270bb2823943cca09c50f62878cc2de21e230fce9fa6cfe8e1e990bca8796412fa0b110ba9831042faa435aa713c3004bb3615590a9185c44162250e906209b31c2faa3f00a913d866c3eb96227b7e393f1ce98e16573613c274c3cae74278f688c98c6b0a081d0fd885574191608f30ac59dbb43ec60a331cb282a74d2d56fc7abe393f1e18da2b39326555f1e548a1656b3e3c2bb4f43a176504c29b71c180233b904e189244172a202327949ae6adb8f0c011cf08880465220a270b138789c2d761ebb0add8751c3e8e15270abd85b1c104e17270bda8d55cac8e1dd52db582c3410aa2d38b563c27d4958f0a5705b697d74cc520b6d3ec55f31eafd60b6d3df55b31e18025f3d3ccd5d31e1876163b049d823cc3de60bf3064585bccc63970c78bb699d6aa18f08530aa38b3442da57f4785398f10c15456f4786008563473c2450d307a87754b6d640dd042a825943b0a098506208765c172e1f2106509a51c56723ca33a959808c2a46314538115a51edeb671231beb5c51e3b4e0a9704ab859b498fa2fa5389187a6c71727d9aab23c8804144e16270b5d87aec118e157b0b638209c109a2030a123c7f8c3b0a1ed2ae23c200410e209d3062882944116e15b10b368322c68ca168aa423c550c3e657047b6ee88cdaa08f0b8536a15811e887609e904218215c152e17973bc3c2d5c2aae6787a71191e1e11ae08970ed39ce1ad70f15530f9e8754ae70f50871c2882e9c15ae16570ac691be45cc260f5283d8255c3b2e5edb388a9db84a6360b970f429621cc90e159704cb87f64128a7a5506128289476a2691b04798322c3d36153b0fd885574c14608d127d45721e111a355f1c589f08cdeb65beab243c88043c4e15bb1ccc5621e4eb215690f138cb844381508785d09fc1cc1ea29d0bf83c2e9c15ae165722fd8befce246389537ad9a41cc1ea0956b583c7d7413a6775b05a982df4147a173d3a83828cc2c3a2678ba83c274c3b660b131982874e445720960b483c20043eba09d317d295e2c3d36099b0f79823cc15e60c0b0b85829ac1836171b0b6d87dac1876084b0b75874ec171a) (ReplayFast.packedGroup 6 0x169d051982dc43e8a08d105d887ae42e621d38ae4fc22b4195a1e130b9885ac411a61d390631876e2b13f0b850ed382e9c3cae1557318f87c3481ba08ed052b82a3410ae0b57054b85e5c12ae165710708289c2d7608a72ec158c7e10ae1da7368f87a5aba3f163b2a975b47e2f2e1e57052b82d5cda460a972b9785bcce83e1ef33e95858ecaa5e0956a08fc295c112e08d70ed38ab843aae1f9733279187e3e1a0a8d064694352d43f701f052b87984112e08d70ed39993af83f6ab517df83194543e56eaba0fc7dcc2de608f30f7987a6c1716163b1d2f99872e03f1f0d052b82a34acdd401f86268335cc6de0c030fc185e5c11ae75ef04f687f9c2d6e160f044f874fc14be1d4f0f3687984edde1fa506329696aebdf08970ed382d5c99de0c650aab907bc14ad49ef861087fd43d5a08fd16b2507be3cda08570f4b87984152e76efa9b7973bc777e635920a7994bcbb160b9b0fcd823cc3de61e9b05c59d602b9df0a8d058a99cba99df1e970ab6923bc18be7b2f064687c34151a442ea477c295cbede08570f3082a5ca3ee6c1cafb7c215c152e1e6104009aad4a6de3bbf2be79053cca5e68412f2798d2aa6df0c8d1c9f58dbedcde17d9049c8295c3cda1797044b8235c3b4e155705ab985bc3e1a0c8d0546910bc3d2d616fa0a782a5c10ae572f2b255b9bee45e0c6d0eab999baacdf0c8d2217599beb4de0a56a337c7fec2b762210ad37da2bc3e1a0a8d06468235c112e1da7263798d643f2e50d4a637c2e842a6a17970aab8215c16ae486f04f493f3a90df1e97054b8300410e20c71062e82e146f2e1f9705d396abc12a21d51059b88384eba61e27314a856ecae5e0bd70ee387dcc2de609f30f6885c142dda08f30f79857cc3c5a0c8b0b0d82e2c143637e105d885b34139a0a1d063182dc4dc2a0931042987f5ab55f165734659921c4382089904cb95cbcb7ba386f17d78565c3b2e4ef305cb87f64128a697cac57c330ca6b168afbc9787e1416ce0837067b85dbc2bde0bef0b0f9053cee5f664f2b97d9d4c1001672fb2978befc4c3d7b2f855b8283c3e3e173f1d2f8553c3d36159b047987bcc3ee60b9b0eb5988baaa5f2d612bc5594be12d62f591c605e4beb45e08d723178769c112e412ea897c206cfdd60c1aa097c29843f420857040082a5c13020b570bcb9053a8c5f08970ed39712ab45f17e7055b85cfca45d722f8aab9f0baa45f5b233525588be70be614f2ec55f0be8f9e1f0d0ab68295c151a0c8d0eab9e0ba885f1e6131ac5e0be9f9e09e905c287e5ce05f50d505d08d704f29e7fcf8b5d856ec114e7082a7e7d5f3c3cc21e96abe7d8d64109e665aa3e7c235c2ada72cf044b9eb3cbb9e17a705db854dce39e664eaee7c769c939e1f5d04e987f7418660bef0b2f82d3c3cc27b0aa4e7dbd3ce39f46dd20a79bb3c123e0a4f0afb8b2c2dd9f0801053087e843cc21e77062782602f59f0b85326782e843b4e6f4eb967c20043fce16b70b07827bc113e1d3f052f9052c829e6752b267d3d3c16ae1da70bcb9053c10026f4f052b829843f420857054b82602de9f6a4b052b53d3e1002087106288794412e208370adb824dca69e4d4f0e9b54d3e103a0b15326085b345ac23a410b0d5353e131a68cb044c82634eba6494ebca7c7fec2e4e089924a7d4f7411b9714f851987d14acf9614fb29a82002829f16f313df9ce2abc9f578b27389912a9c9f0a332b3e828f2ac9f3ac112dc5993e16da454aa327c78d4f89e158d159b5a93ea49e276f3a7b8201aa49f0abb0b5d8749c756d7c4fa62782b5ab89f38b11d808afa2989f2c1932278acdaa89f309115b05913e11ba17730a9e8315c11ba1e3d066b9963c3c0a170506828755c192e0ba7157087a5c9b1e0b2f043794e3c5cc20abb0b5d94372a71f37971cb087fec2b7609fb04238e9829b1f450d1730981ec3b2d658fa5478305c136e1d4f049c82e14831e156d10229fa3a831f574b04ef5fa3e64c635852b47833b4911e1fdeab47ce9dc5cc2488f0fef9283cd9ee16aea547c325cefee1f973efb82e9c55c2648f0f4b9323e170a27b71d3b8b982c91f0ced05768795c6b0a09572447c200410e21f5d04e987ffc7dde5f8b107788bbc89ae0c8b054585a2c11e60af30f798562c3c961d1b05cd830ec14b617ab0ff585a34193a155d060e8287414660b710a9896f24bb4216651982877d42bea09811f51832b41926164d0526828f43c5223830ecc8a18a941f0801043882514e98e1ed13d2a984f43f620c8b0545823cc15e6158b0f258212c18d65bc925f982dc4abe608e334b595eac2e82088d04ca5dfde3d4a1da516b08ce641876093b047982fcc1916178b3ecd957dcfbef156d05d387a5c3cae09392823557de8fae4b57102282b9412721e4f04a78c24495b551f784f487e5cbdee7be7159b57bde15ae5cf70f0287614d5ee5a570fff8257ca6ee1f2eb57bc78d43ffe62f73e7b856bac5ef0945353b9395af9ef53770ecb573de3aae64f6b67bc85442a8e74f78edd87c9c756d64f7864b9ff5ce4ee2b37046e8574ca83a7d770b218790c110a5a570ab694ddcbfce1ddf04d785e0c848e17270add8789c2b1a1722a9bbc7ce4128a6a77252b5f5de94ee169705b68295c2ada166d062b960ac3cae309105d38300412ae3b81059387aec190e158d206e90d743eca1d970fca85ad4106a3bc3372d5a9de2f927d56a53bc5e0c82f9727784429695cbe6e1ea50ed28b584ae3a20452a7e8d86467320c3b051d858ec3c76093b047982bcc3de615f305f98322c2f964a290555854ac3f360bcb0bc587ec42f620c030a9c85d442c6267570bab986dcab6e0a5724db8acdaab6f0c01046e827243b92177722f687fda936f74b7271b96adc12ad61b7846e8574c2f461fa30431990743ade0ad30f328749c65720804ad5bd2d5c2aca1f650f2b82e5c3b2e692b042982f24a50209a93e895d2de3b1a398f16b387f8c848e0b270f5d8209c167a1f951a518eebc17923ff8af9bd605c174e17570fff87d5c19ae57eb052b85e0cac6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168b263e823cc15e61ef3052e8765c3ee61ff30f058562c17360c3b0425874ec3fd647e705b8828cc2d1a0839046892db4dcae15910bb182604147a17a921ab62d062fb21e39042b91f7ba683ed41042bb8d06a9fa155d0f4d8566c11e61ef30fb98562cc6b5ed41daa085cc4abae9e4104c282e5b6a8308010fae85ec41916168b047987bcc2b16166b040d8746c1876159b16b09060522820815050a832b322831f5d05c682ab4195a16fd04aa9575ddc829e41a06e8795bdc8308010ec28765c8fce16a56320822343c3a1ed5049090ea38c831e570b2b82e5486b5ba4185d0a7c043e1a1f9705d38325d04818a4184388562c18760b7116b0833442aba3f5905d860907b88255d777808795bb883156d4c2087814170a09850ec28215c12ae1d970f6887a5c59621f7304798322c1762173105cb6610750820956f420efc0410e1a84184fa82d5c10ae08d750c0820752302ef81165887dcc2de608f30f7987a6c2c768280f7c0c200455c21e9722869921c132eb381047987a6c2aba1ea50fd2831945ac2d481051d854c415e6a08104a582084c6adb3818400821c43eba158b0f2587dac18760bb516b0855741336159b057987bcc109616eb056d85a2ca3feea0105b88565c2a620c250ac495ea41042fc810b20879042a8217052df6989f42ee991818b4e82a75dd01a1818fff85a342cae17eb047987dccbb7e3fe6f740c21c413a6e68104798322c3f16161b5d40b1a03cd031f731658b1a0655c21e97228688b8375030885165885bcc3de60b8b0b1d82dc414660cd10fa282ec43fe21d2d063a85b3305032d610aae7f20610021e9b0acd823cc3de61f730f0585a2c1302407f04c875206100208710f52876945ac23399061d824ec11e60bf3064587e2c2f160b71066895eac176216410610826034103080104058322cff7e0960df80c287454fa5da0cf80c215d1e01ef018ac68ca44ccae3090c780c235cc1fe1fb53a7f855b4103a87010ac6aec030e032ae105ab91d6b76030b5738919bd6c59621e9705c28325de201f3018400821c4d3fe5f8b2bc587a6c1336de010f79823cc15e6171b0ac58572c10961fcb0e9d82a64a3fe7a7f05b8826042d3a153104108588487520cad05528e4ec1762094d255a7c406174e0957640087a5c6f2e648704cbba8042b2e59ff6f00c200410e21e9b04cd823cc15e6158b0fb58212c2dd60bb528ff97bfc16e209810b4e854c4104261fef500c9d64b10e38ef05cb93bcc3b2e17310f6882ec3c4030801043895e2c5f4a1ef30f4d8266c123608f305798562c2b96162b0b7585d6c193242ff04c08208418420a21740082ec419a249fef400c2e94154a0b58e400c200413a60c9d16f79b57c9efa77f30f4d8266c11e60af30ae5877ac3a361f5b061d8212c3f9616eb0bad874eccbfe42ff04c0820842c420c2131df87fd4416261ff0fe19c53acbff0801277f9d1fccdfd59ffafc59a7fe3f4a40fea4ffc2dc42d3a61fea8ffc3044af5561ff843882dc4184a43a8af7fc20042c8255bea77fc2a64ccfe7a7f04c059bfe100208710fec9713c2c820c1104c082dc4184a2f04a17fc20043eba09d30fff85904b77d74ff85ab913fcc9ff166d04ab513fee2462cb1064b82e9c3cae1e9705769c11ac1ff41eb22bf503fe10021e7304b987a943b4a2d61061d828ec11e60af30f4d8252cfafe165d27d4909a419a25722bebfc200412ba3c110a9885624176208213cbe515febf7e617f15708255c16ae0a6d20a78b2c2c2ff0b570ab69053c7fce0b851bcb82e9c192e4c7eb33fc2004104263bebd3fc200410e216410f2082504af560b710a9882ec4174a09a505cc531fe8e961656ba3fc200410e208210b488260416e216412bd5521fe100208210f488260480ff15313fdfc790417615fbfb3df82b942cae1e5705769513acf7f1e570576990fc2cad5bbf8f20855043eea15cd055e8fb02c77f08010fae8588493dd5dbf849c99d2adb7f1e2d067687e5ccb7d55bf8aa0855d2cb7f6edf04f491afc2fb20ae50f1c8d9442f2e0a97042b8235c3b4e089704cb82d5c2aae565f2e7b51afe152e0857221f878142eca1d85044b9a57c2f2e5d3f325f85d7c3b1a1dd50bca90d6ac97f5f3f0f868595ce25654ab0fff8795c3b2e1ed10fd88d4d42d155f3fa19f8769cb67e0adf0faf82d7c115e156d2f4556cfe3b1a712b046b82d5ca67f1e572f458765a867f16570ec6952aaba7f1fb5046b8555c927e453f0f869ab6a8a7f1da705ab82e9c192e6f46a49fc769c3b2e1e57040e82d5ce87e156d0f688d614408a1fb10aae8322c151608f305798206c10961e1b1bf087b342d9a1f63063a9e39c72c9743f8ab688114bde5643f91f089242887f3651332f82e9c112e08d70aab82214192e179705ab8595c3b4e7bdf2b2f9bd1c41722a44a3efd47dc132d7bdf8f86822344f6e1dd5216582e846a720d153f6f8765ca2ba15d3105c8795ce98e20451ac28207493ce55f30aae8f28c7c22739b11805fb7e11ba087d16275bb7e152e56df049c96b7aadbf09d704678313c2a9e535ead6fc2e14ccbe4cdf3e6f87e9c19ce081725af5f37e10ae6b5f04289197a99bf1f5d04e98268c3b460ba30b8b829dc15be5047352782f7ce2be1daf0b82820742ada1ed105e787b34128a151b0adc82fcc11556b5f8aab90d7a96bf17670b0b9757aa6bf1f8f05a79757a86bf0b570bcb9757e3b4e455eb6afc586c3c3608f305798266cf295455fb0af8325c174e495eb4afc2e8471b1495fa32f87a5ae2bf564f17309f9f2c2bf17d90572878e4127236510ec79193cacbf0ba110a85997e3b1a339ea32fc5634991d7a5fa00f905f4d43e411f05d08ab8419ae08970fcb8755ce8be1f830f4b5d17e1802087106388274c11ae1e9705c29627c12a21d510bd387b5c186e1e370f5b82edc2a6e1f37368f82a34191a09350f869c0bc166e08ed34659d74cc52a0cb7044c95cbc17ae0bc90fb9833cc2de609f30b82823cc15e61ef30af98322c16560b1b05c5858ec3a560a1b05c69727c153a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17fb0b5d87aec3d0e08a70643bd2443c661d25391e7d2462d8a7268da48e5f8549220c670b6bb024349231fff48488245c3f6ea0111c4a8c294e2466f5b69f08be9595425d1f2eadb544321238091067087e9d8123a0114f8860247002209e9049cb284506219f119c4a8c294e2466f5b69f08be9595425d1f0f4d8266c3de608f3057985c6c2ab61e0b0ac587dac3bd6160b0b75874ec150aaa11040e82a14583ee1117bf060c477a221da755f06f4474a423e6505428769ce2466f5b17d2b2a84ba3ed5118f4d8266c3de608f3057985c6c2ab61e0b0ac587dac3bd6160b0b75874ed5422081d7bf09f66dc223ce11064e953ac2cc6a2a1255a832943e8ae201243fbd0839c230801043882ed5e6025eff04c08588418420bb1066882dc41422169d0aba879341959aa11b4839f66b9423080104388214418a20a510f28820dc2c6e16b70edb831dc2e020937042182a15702208b705d885a2c3de6159b0ac6914342eba2e61040e983d42e6db81184e982ec41916168b3161823cc3de6166b0e8d830ec2b36f9215e10680471d42d3e0e008e0c84149d80118ed3a3f843c5a0a8567f08275c8eb65c46e7f0e3a843d2d8fe1844baaf83efc3081d4050b7c842eb997e18ed3b2f84112e08d70aab85e5d3d41bbe18ec1b588417f620d923376af862ae6d3e0e5f0c5d2517c31697159bacf87b4420ad6e9f0c594c2eda2b370b4bb0f86192eb5e10bec824e43c720a390f4b832142e929ea163d092eab6bc30a850ba4a7a843aae0c574b70820758f420957066b82e9c3f2e1757052b87a5dc9c2aaa10f7287a142b0a0b970ecb87b453e421d630f86ab6843baa450d1cf0b41845cc215cd068a87ad32dc39ae105d08255c19ae1f970bab8295cebb61e56cd70c7e5c2eae0cd74e7082e9d05c2832104ab8795c3baa603b0fb69a56b05c30a4f0f27b93843dca6046ce70c27a555420ba77270ae1843dca1585052b91e1ca67de4e18f4b820043eba09d35550af584111a38b16f109bd6c614a3895389187a6c13360c57066b8295c11e60af304458562c12561deb061d822ec1096172b0e9da9e843b2ea361040e8ba150142efa10bbe82df43afa15530b31828ccb9461e9d1c9d820943fea8a410410822c346c31e573bc39721c1742655adeb0c315c19ae08017a3082075dcc21f0d22868295c5cc29e610ecb8758c3da2ada144b0be8841762b16106108260469720960c4b0c322d7b420a8ad8b0c20042a8215cd0b0d8546da0c208f305f9824ac1156a320cf30d956cc0f5ee618400821c43eba6f5b18528e254e24680a10bae87a6c13363585047982bcc2b161e4b0fb58206c2dd61e1b05da8df84b9d65eff051e8260416fa0c2104108554c17621663066882dc472ca393b0ac47d18770c2f8613b118255c3cae1dd50fb69a56c8f0df861c4308255b70c31f0d22868255c3cae0a571730983d310c30ba12691983d43cadd0618b0d8786c123608f3057987bcc18760bdb059daf4842aa5efa18fae82234dabe512f18528e254e9d637e14e5079e86462a09d2d3d0ea6854c41c7a1840e9d1adcb422cb117428df8c19160a8b047982bcc10360b9b0f0d8df846c3ef6a10ea982d4c2cc66a34ded0c23cc15e6081b0f0da56835b430b9b042d823cc2be6161b050da56866fc21eccf2d0c274c1716178b0f7982fcd8642734d6090824ec5a29a9a1843887d7413a6433b05b89ac1c3aa615536d508798c147a0a330ebe8589481459ea18546b12842e9271232b9763a86190a9aa0fb50c258dfa41b6a18ac582e2c11e61ef30eed87e6d0d437a157d50c754cabb60b52ed50dae1c3eb99aa1e6508e505d941aaa184218295b95430c3b049d823cc17e61e9b0bc58e5045f49a2a18fae8274c2aa60b5305be8344c9c9d9ca1ae75828f3d94359811b0fb248399430b8b0bc587bcc17e61f9b39a6b0c84127655dae250c2a35714184a18fff8ab843eadb8a1d4508e504add630a53d0a6a2863eba158b05c5823cc3de6096b0b7987e6c6d4a7a15325160286103a74eaff90d40543ee5bf218b81aec83be4336790acd67c8612da1d63040e8befc712a15530bae87a6c133608f30579830ec3a76bd20fd90d4dbca341bb21ba359853ceddd9b21867985bcc3be60af30f7982fcc2bb6163b062d9dd6c3d25a3218e9c88ae386431f9b709060c86c1c6d520fe90c5a541599bd218fae8274ceeb61f130589828f41466161d0ea29211baa43b9210ed38225d9441a52184e98776c68ca17dafc90cfe942eb9b9218573824dce2462cb133278295b9243389525fa8be943aa61e9b1d209576bc24317db1b0f8754b82431f5d0fcd9deace699be21a6ad8754bbc43080b0605823cc3de670a2e710cb2c4fb358e21b0a78e4fbec430b950f4696dabac4316391408658863ffe664f04af698862e0a74c716b09239bf4431ed10b8287ec3b4431773062bbc883d443151f2b9792e2b9443712330a79f07be443175769106c886cc9e1e5ee910de97c3c6a17830eab8335cdb7e089776106f0863eba0aad3f76832b3d8431da70aab85e5c152e9420fa10c21c416e2153121d465087748264ff756087e5c11ae158d05ab82e9c192e0857481087814110a170515709363c3d2d90219c898d614408a09571f7788bbcbf160c8b054585a2c11e60af30f7987fcc3c16158b0f2587d2c17360c3b045d8582c10960b4b0f0d874ec3fd6e3c1157087a5c170a450d1730b1a03c7830801043887d7413a61fff68e085a34193a155d742083074143a15f50efa828cc16e2162520518324caad61691054885a4c147a0a4d04c0825a42c5228633e8982443a3830801043887d7413a6081d04469135dc68260ed0b4e82a7416e20a330fa2959f43ec6767d051e826042a520b31043482b5460c61721041c85643d5830957046b82d5c192e1f97616082e1412720ba736a18795b8583fcc1044287a5bf9831e9745a08215ca9fa8cc10f869c51c83d58cc1e9a0832742d3a0a9d0400821c43eba09d30fff8795c15da9e4104c287614172e173124be8322c1516) (ReplayFast.packedGroup 6 0x15850f428765c172eff216058793c62b2e31597f38713c63d2e08430f2b8325dbb22a0f0cc78dfd142de9e8f1e478a23c351e3ae314e18723c62b06b0f0c478ccee5a1e2b0f1eeb88295ba1e3e5710f2bbd88412ada0f185cabddc4108633b94ec887ad59ee22490f7b8c2fec41b262f2e7b8c300598a20c70fbb8c7a5d67c2158319dc8ed85cae20956e3b8e55c42cad87718f4ba6dc42caedb71cbf08295b36e31e350421914343cae67870f728a004114e16bb05fd8591c113233610fca87ad37ae31f0d5d28775c7f4e2442f4d287b5c61a0a17055348735c6191a8fd147107d5c63f6ab4910546b00432ae3abe172b8f328552e2361f05cd8316c11e60bf30645877cd9c41a971c4b88b2c4bdb589718fb985bcc3be608f30f7982fcc3bb6163b062dbea83fce3f0710fcb85a5c3ffea671054f87a7c133eba5106469187d48e2d2712b97699c6174e1fff4d3887d5bf4e30c8d5d286e9c61742580344e8669c62eaeaa70f538e27457861aa718eabaa644191aa4716058b49c613a61f730b79877cc11e61ef305f985f2c3b561f1b066d8776c1716163b062db24c4f42a0b530e999e9f348e30945272a95cbc166ad53119cc90854baaa0a250ea9a6c8416a5f07184e9a36c418760a3b0b1d823cc15e61ef30ed5825ac3d360cdb0eed82aac3cd60a9b0aed85bcc2a561f9b0bae85574f42a0c8d0ea982d4c2b6687310400821c43eba1d9d061282a242cca174504a287b8c2a720cdd0b5e8564c19f20c690aea8260414c208b4c6d8fdcc574a20c8d7358821c413a60ca505a285d14128a0a3326049e85454f6159d0aae87a6c1336159b047982bcc3de61f730fa5858ac15b6168b0bed95cbc8b8617b10589826cc12261e31044491b0b2d630b352c0179ac6baaafab119cc82895fe61fab18fae8274cae5e7c550ea982d4d61620a33053188bf42dfa1efd047ea12c42aba8cb10ece9dd54deaa0c250bd88336474ae0c8ac658c326c153608f30579821ac12d61d8b33b0881d30963080104cd8566c15e61ef3063585a2c3ad61fb129b0881d3616309d30512856cc2cca2a790aae702c774a2572f2c017fcc63ee60cf319cc823cc15e60c250f4d82a6ccf55f731ea98ada8516620ca50512b74c4193abb30c398d5cbcf8aa5edadd98e6cc4ae5e4154cd98de85414065981059a9a253166309d3569882d142e8a0a3327d48344c2abae9310acd8d9e5b541dd318aae96d55ea621e9ad698c5994942a1dab7a98c23cc173686a0ea98c7d743ee61df3047982fcc3bb60c5b3d0a988d4544e1d52f498c7d7490d209d2e498c21c43eba62350b9e832f5b542408122d082dc42e8a0c2519cc6f8c63eba1fff051e8c4141905ae31843887d7413a61f73067985bcc3be6746b047982bcc3de60bf30ed587a6c19b61ddb054d858ec18b6361f311a82d4c3aa60a3d2aed9dd6c122668210f716f0c62eae0a857618670c6c29efb20f618e50c43c7209f542508265d1fa22cb1370d650c78862ba510ac18295b88630c01046eb7f442fca16150f0a858dc3dee1f6f064f82a7d2062b4910e8f640c6131affd10f5a8591d63a20946ffe8c547d0322ea20efe8c2e9c192e1f9767e86bf474ca2084ee7e8c755d0fa18fd18fb985bcc3be608f30f7982fcc3d361ddb4ce861f4757a21557042b82a5c112eba51052b6af463c6af3d10aabb2743e7a308570aab8225d3ba21e5738059ce2c152e1e971ff3b96845d099dd1dce887a5c152e41eb0b2b8cee476c20957263e9747d99421ef30b798ff9cfb35b9d18fda82a5d692199d18b1d8316c6c3ed690e4e8c225d24a189d185d0a0743e3a3e7a13bd56c7462d7615bb04538789c5002098d2b2a6074613a61fff4b6887a8c3fa60833068b85c5c14ee1ebf0edf824e54ca196d18fffa73441a32176d4d688759c3fde08437f2866b463ffe8ad1048b82e0d2c418ad18421a4b4419c2664f0b7364b463b4ec2d13327854db85a3fcd133278757bf9a3dcd10a9fb4543b9a3e6515328673463ffea55146a8b0345c9a20c370ff78287c12729f50f268f63443dae1e370f5b82edd0ca20b36ec68c5db410ae84a177a885afc3ffe0b17054787cfc177e16df6250a424381a31f85067b85dbc2bde0bef632867d462edaef518bcb8200410e2085753a8832043ae20a175a4887b9b4ea3ed510f1a8b984157609bb0b5d856ec144e0aa741a8b8d4414860b0f0a9fa424411bde351d328827b448022120c1a8c7ffc111e0b3f055fa924419bded51a411ac885f4a29620c6a8c299c2ece0ce7040b8585d0ca209e6d2a8c7e5c2eda1da7159b824e5dca291515f28827b4102e1eb70f9fb7645a2a35a2f062f645462ece0c3704f78287dbb22fe51b327823bb7ca30ba7066b8325d4ca1ee518f0b85edd2ca20abb0b5d8289c131a3114cb28cb9856441e6518421ac8834ca31f977d287194615de86518bb6ad243f4a31d5749286e946150a9a50ed28c330c40a59a518f1aac643d4a317470f5d85fec3c8e3f60f928c237419861e7d067a6494610aec2510bb6acf8384a3e991046bb71442ae6b3e0ee28ecf842ca60a9705aba014398a35d0d72c89cdac2faa16e50f7282594188220e105138589c2d761ebb0ebd85bec2f76174704138cd84e1960cc30688825f42de20bcd1c91601477f221fb548486fe47eb22bd9166c887b943d0a91910b2b8763467720b9779c88795c76c20b9504ab87ad4af1608930b98825543de60c1b0b8d97ad3e7230c4d59c8c317441c21e2718e7856ec3b8e1eed0eea8fc037b230ba176c8776465cc29d9193229ad5bdb236f4f17908b9839b2316575ac8bd6461086d190dac8c295c83d633b972c8d14348e962801045385aec17f6d991844c8a1bc3e31e9918f1aaa64611ae0b5759f0855cd2321b191c0c89dcbba32308d748c8c295c152e772f0542a06463ee616f30ef9823cc3de60bf30f4d8776c2c760c5b3d0ab5a477c420b52cb48cb9844c8a7786d348c300411ba15d36d10827242b921dc90b7b8243c3e1e1e8f0fbb85ddc12ee09390fc182c6417f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc9742508e1443caee57151c487ed57f12a789052b6a127ed12cbe10b29855cc18ae1e350eb6a5f842c9efa515d3887c350ee1bf89e5f0855cc3adacd7154786be2797c216530ab9875b4131a9a88ebc4c5e5d2f130b5773c4c555d4f130a970ed38225d97c2dd890bec824e43c720a39054285d2410aef68965f08594c70a253aad1c4f2f842ca6157361f08595b7b130b576ec4c215c2aae08d746c46b62797c215731bba63627b3121fb50ec6b2f842ca638510fcbb2f842ca615730ba4a5423b313158d0ba4afa258312f68965f08594c2ae61e970fcb8210d2d229b70e0c4f2f842ae60c8563b86fa262edacbe0ef44fda2597c216530ab987ed43b1aeef0fb44c55b5cd1215730532a2f83cd1317970aabb2a243c0a17a5159bbaa249c459a898fdaad423d51316530442bb5c395131749044b8335c11ae0a9745f08594c16aebf090f868769c10aef80971f887e5c2d2e2b370bab82e9d09420c57404487ed557c21e97064b8755d5542db714e84914345cc2ff090ecb8758c3da2ad0905cb87a143e322faf044c60227aa121656ff84c56153cc1bf09842ba4c243ffe1da75ce8a12858e121f67051b85bdc3ede17ef57e88207b8e1316970fff87d5c777e8b090600821043c2ee50904f362c262eaea3097284b8c242c9d93098ed3b8fc3c61383097d2868c263ededd090e8f60c2618e20af1059bb7426131ab508ce84c2fecff9e1ffad684c224c2e621553386a82ec36a130a976a84c215d2a130c577284c2a15dde20c4d7a0482e85c412c9090f1aafc848c3eba50e484c295c18020c714904af8242bc20be14084b8fc42ccd8109866185e5531e1be098600831c43ebad20904a887545641209e90421aefc46fc6860905be82cf57c6186098aa98318c3ac60bd70ac28330c1152179504be949a414f1b209f1f88575ba4132e6149f8648262b069d90f104c31c42ba60bed0bf68305c136e08f146048297da7e217955378630263c6aa408fa04e1fc550120c1704db8297d481384095f908753b0813fa517c04e60254012572f5df866026166a0a033a4a6a0277862c00904f482e9c14ae96b12c0195cbd4013eff10fae700263ebac7f1064695f3c166a572f77f8c7dcc2de61df3047987bcc17e61ddb0b1d8316de3a20b52e3f8f8fc4149d87f1f9f88210d27e1bbf19bf18ff8c3aa60b5310f18598c3ac65c54f9f8c2e9debe293f0e9f8f8fc43a9d93f18f4bb8fc6e8d6e5a116588df8c5d0a0c8b047982e6c1876361f73d08ff8c43c5f5f1864b831c42ba6f9f10bf68cee5cb221ee559c87e7c618e215d368f882aed3b22aef10b5d82fb417f60b474f78747c618e215d36f7882fb46772ef7159c887b95b321def18bcab3bc33de3f251044c7bbc63aaecaf0d778c7b95b4a1cef18661833d42e8eea510f5d87b942c4e58aed378cb9843ac20abb0b5d859ec168e0cf5057a8270c3e21caf1f47882e9d89e21e9775388325c14aeba712c0182cd519e2bbe104cb8760dc9e2ef71228696f7319e3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9d37b44b2f842ae6bac90f518268c3fa60d170b8b821dc14ee168f0f5f82f4c2fa60bdf45648557c2e920a85706488c0c3bb60bdb0bed820ec11e60af30f7982fcc3ee6158b064d8276c1136159b04c595cbd5b127115206a99a6c191a155d1f9187673759315576d64f2f842e920a85044b8769d65918ac9862b878d52f11b2c9866b85a5c566e15d30eabbb3242c661e175e24b5d2413d2e748f664f332413d2d748e664ea325719209394a64a03242dcd94c9fb448315dce920a370b77a362419ddb8c9fb448315c149e166746a46a327c192d0c90b338213d2c92164ee864c24e4174ec0c8f064f2f842ae697e0e064c7e5dce9180c98f1a8acdc3aae093905d3bda2418aee749051b85fbd7b1216eeeba4f85243c6a8348f3a4ecd251692175765f08594c2ae6ab494524af5c52a11ab49859baa1242f3d8b49e5f0855cdb6e1b349fb448315c3c6a1e570bab8325dcf1183498fffbda2418aeb5490fa78753c2cce174f46a4c575d2f121e4edaa4f2f842ae6e571159bb2f842ca615730eaba65243f6ac3e0cca4c2e9c83d61f975e2485d5d97c216530ab9a6a25b491e149e5f08594c2ae6f5716f24b99242ccdde498b4b87ffdcc921f4f05278593c3a9e084f0ba7a59277892af88f324c295d97c215736eb8879843e1a4a4aed24fda2418ae179f059bb5e2416bd8a49fb44b2f842ca61573062bb2bc5bd121f0d0527854dd84a1bc49e5f085f6412720a85066b85d5ded12cbe10b29855cc18ae) (ReplayFast.packedGroup 0 0x65f085db4152e08570bcb87ffdfb921dbf059f82afdb591fdc98eab82d5c3eba))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| neg 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| neg 114)) (b8 : f 8 = false) (b12 : f 12 = true) (b32 : f 32 = true) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b114 : f 114 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 65, 97, 144, 152, 193, 207, 229] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| neg 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 97 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 229).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h229 : (2 ^ 229 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h65, h97, h144, h152, h193, h207, h229]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek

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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b48 b72 b76 b96 b103 b114


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x838303a081d000e0ff683fb607fc1bfd05fe80ff06fb43bfb82fb037f407da1dec0ded02f6c33d813da01ed0f7602fe867f781bb06bb415da02ec1ced0676c09d831da08ed00760fb6827f707b60bb681db436d816da036d875b035b40ada196c096df00b60f36839b40cd803fa1a6d87bf029b404da1c6c0c6d077ee046c186d0436801b07eb41f5b0bd603d686eb41758075a1dade0dac05ad0cd6826b006b43d5b0756035686ab41558055a1cadc1958095a18ad0456005687cb60f2c172d039686cb02cb7e032c1d2d0696814b064b4125b00960f16838b40c58345a06fdc1458045a1c2d06160216860b6082c002d0fe683f306bf42f9bc0f9815fa1bcd05e601e6877360dcc05cd0ce68273007341d9b81b306b34159a02cc1ccd0666c0998319a08cd017e0066f873f07d341e9a174c074d0da6c1698069a1d4d06a602a68653704a600a6879341c980c9a1a4d829300934389a0c4c044d0c26f0426002687e342f180f1a1b8d82e300e343b1a0d8c058d0cc6e098c018d0f4683a301a34351b05460146872341918091bf862302234011a1f0c0f0d0386c3618161a030d0e860686814370c860486804343c181c1a0cfd818306834141a020c04fd0e06f06060206860341018001a1ff583fd05fd40fea1bf40bf501fae1df40df502fa867d027d403eb0f7a077a81bd435e815ebe02f41cf5067a813d063d411eb007a0fba83dd42ee80eea1b75c16e806ea1d7506ba02ba865d6097401750f3a839d019d434ebc14e804ea1c75063a023a861d6087418fd003a823f07ed41f6b85ed003f40f6a1bb40bb501dac3b681b6a05b50cda04dafc03683d6a0eb5035a0d5a82ad602b41cb5065a812d062d4116b87df03df4016a1f340f350b9ac0e68366a0b35019a0e9a834d7814d05df40efa193409350dbec02683c6a0e35031a0d1a828d7011a0e1a830d416f806fa1d7d860d020d4006a1fd40d7df02be0cbe825f402f83cfa0e7d819f069f414fa027c1c7d0deae0bd403d5063e811f0775430fb06ea02ea8675413a810fa007de1ed41fbd076a83ef01b5435ab0bde03de82b54377805aa1cd5c19a809aa0bbd0c6a01de876f608d400d506de87d5016f7f83d505d54337a07541b5504dec16a806aa0d5502aa0caa806f704aa00aa879541ca80caa1a558295009543d7a0ebc1c55035ef062a022a8615410a800aa1f9586af02af4057a0f9417950e5ee07941b9505ca80e5076541b2b02ca04ca832f40978032be1e940e95034a86a502a54317b014a045e832540178092a1895c1128012a1f3d0f8a078a81c561b140b15018a8745034540a2bc3228122a01150f0a070a818561a140a15010a870503054082b860502054002a1fe40fe50bf2c0fc837ca0be501f20ef2fc1bc80bca19e5079e04f2807961ee40ee5037286b902b9405cb87390339409ca18e408e50072c3ec81eca176503b20db282d9780d9075941aca0564196504b2c02c83cca0e6503320d328299701320e328319408c830ca0865801903e942f4a07a41ba5f05d201d2876941b480b4a19a58269006943d4a0ea406a50d52e0aa402a50e52832901294314b0452005287c941e480e4a1b25e0b2403250e92834901494324b04920092878941c480c4a1a25c1448044a1c250612021286096082400250fe283f105f17f03e20de282f1407883b8a0dc5817106714138a01c41ec50762e06c41ac5056280b107314198b02620c628231401883e8a0f45e174407450da282d100d143a8b06a202a2865141288028a1e45c1c880c8a1a450522012285cf6073c1b3d0e22831101117c3088108a00450fc207c285e1607840b3d0dc280cf074f4070b8761036140b0a1984098500c2c3d081a7a053d0c9e074281a1786a102a14050a1c840c850242c3108110a00850f82078281c170d820582824f406083a0a0d05814106414027a09041e3df838f078140c7a1a3c0e050302c1478340a0a0501020e028301702020c02800143ff01ff217f981fe06fe417f203f8023d0e1ef061e06fc827e41df00df20af980be073e419f204f818f9047ce00f81f7907bc85de01de436f305bc01bc875e408781af3e0578197904bc805e079e41cf3033c0d3c829e404f038f20c79c3078107a003d023c0c3c87f760fdc0879003c87ee05f741f73c0fb80f721bb905dc01dc876e60db81bdd0cdc826e006e4357382ae00ae439720bdc0cb9025cc07b8317208b9005c0eeeff87ce03ce42e7207380ddd02eec33b81a7205390c9c049c804e70f1c071c818e4347014720239870e030e4087209dc1839041cf001c00ee87b743fb01fb20edd81b705f640fb21bd80bd901ece1dd80dd902ec86760276403b30f6c046c803643eb01eb3e175807590dac82d600d643ab30d6e056e80b740ab01cb20659c34b014b202590e2c062c8116618580859002c87e603e642f33c0f3037320b9901cc0ecc836660598199904cc806607a641d3381a60737435320a9802990e4cc193009321899044c004cfc3e300e320cdd026e0d8c82c6603181d19068c814606464123380460786431ba0e1806190d0cc143011ba02190e0c060c8106786060206400321fe80fe90bf4c0fd037d20be901f40ef4837a702f40cf4827a403d01dd206e986ba02ba405d21ce80ce9f02740c74823a401d03ed20f6985da01da436d200dc1f5d07aee0d68175d03ae865a025a402d30f340734819a434d014d21c69e0c6804690c34821a001a43f5307d40bd481ea43750175203a9c3b501b5205a90cd404d4806a61ea80ea9035486aa06d77f0554015482d7439500952035d875703574115200a81f290794e172807290d9482ca0157406530e9406948657412b80a52015de1e5c0e5d0c94824a004a43c5307140314868a4145004521c29c1850085218290414001487f2617c8065d03e4869702977c04b838ba0c5d022e0de482f2603c81dc906e4817206724139380720617410ba1ec80ec9002ec0d9035921f9d0564016487327833201324319208c800c90fa4c1e902e9207490da405a480d270ea406a4815241f382f3a079d86e703924173a0a480249f871203124073a044818490424c00903f120f890bc403c486e2705c401c4876241b100b1219898262006243d120e8806890d44f05440144872241910091218898222002243e120f0807090d84e0b0803090e84834201424321304840084878241c100c13e1a080a09010487020302408130c040404800243fe01fe217f1c0fe037e20bf101f80ef8837c605f019f104f8807c07bc41de3c0de035e20af101780e78833c604f018f10478803c07dc41ee385dc01dc436e20b7003710eb8c1ae00ae2197104b800b8ff0f380738819c434e03b3a0a71809c071c418e2047018710438e00701fb10bd8836701674333b0dd805d880ec43b601b6205b1e19b009b100d887ac03ac40d630d58055880ac43960196204b1c1338033a08b100580f9883cc6173007310d9882cc00cc7c3a601a6205310c980498804c61e300e310318868c028c40463870c030c40862183008310018c3fa02fa207d10de805e880f4787a7077441ba205d019d104e8c03a01d3a1ed10768036886b47056801688734419a009a218d18234003443ea20f501751f81d401a7436a21a9c0a9d014ec16a006a21d5106a802a88654704a800a8879441ca00ca21a5182940094438a21c9c0c9d024ef0c4e0c288214400a03f220f9185e401e44372203901d9106c8e0590199104c8806407a44113b004e0f8e83c7439200923e18900891004887c401c741e2303880d8882c4406203a220d11c0a203222091100880f088384606101a1105088084070441823c08203022081100080ff083f8617e007e10df082f800f843bc383780178433c209e001e10f70c1dc00dc21ae10e700270fe18e008e1007087d803d842ec303b00db082d8406c0363a0b1dc06383ac20d6102b00cb087476096001610f3083980198434c3c14c004c21c610630023086186086000610fd083e805e840f4382e8034740a3a03a0191d0ed0c1b400b4219a104d000d0f87a803a84123a0aa002a10e50c0238194204a10c500450802870f90079081c843640164203218748034840a42192009210090f0f100710818843440144202218708078741842042018210410e00201fc107e0838705f040f830de005e080f041b800b83f0ce004e0807043d801d8206c186b002b0405821cc00cc10260e18c000c10fa083d005d040e830da005a080d043a801a820541e1940094100a08790039040c830d20030e82904048038820c41c08803082084100200fc083e06178007810dc082e000e07c3b001b021a1d02c0050e808761c1c198104c0806007a041d0381a006a0415021c800c810240c3100110200810f800780f0380060e86c04160006021d018340014043202090001010f00e0e0006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8889b24c562c149623089d24c20043f421c610b404892639060a450ecc4b126173a091d18c449126132614c705638dd043ab608db059382a9c1526169305718810267131d7d17f848e26173a3e890fb58760c3d6616ab0e7a4a62611b6162698c4c5e745ac20b9c9f44c7a4c49123fa10fce892244d221d9d0fb587acc2d560aeb1b84492263f3a1d9b05cd856cc17661eab0f758dc2641621cf49384c217466120a929584c7c342d85330984f187b7246131619042c4f42639c61d329684c309c2c4e1d5b046d8529c3e4e2dc09084c2ab4175a0c3e9704c78ec3ab62609859388f027413085d14e8824d264133e810b614882628ca0ba5043387d5c14ae20089c04c536c114d28098b938c0262eb61cfa9004cb6c448e239f097f8c79f429b937f18ed887a4c2b0a1d851c304cfc62f4609d291f8c5d143e8a3c6096f8c56143e4935f18564853724be31cc90ff24e7c665e22ef113788fbc243e3084d04694fbc63e1a35d09778c2eb4135a09de9378c521c29b62af1845388f0265e32ab11a7848bc6294e1da70b138a3c269e30bad0f6b493c63d7216150b144a3c610ba33711078c2174132614830f6e8254c163a22d095b8c217466e33e81046148dc6123a16709eb8c2fb413a52d7185d987bca6ae308c905b4495c62a520b689cb8c2c442c1129718ff087e743d2615850b7687c9417e21f450ea88514c2e0608d3054c820f43d452471860082ec410ba0a510f2882eb412ee23c105938756c2c8e1edd0f71851542e592db192d88d6c6155a0ab692d8c2eb4636139b18f868a6c67562085c98d8c3004155a0c3f04d68cac43ebd26b184468f64275633691049a4aac6180232b194b087c3442a22cb18b838521c3ab614db0a538229c5b8120b18ac1853727e631f9d0f498767415da14530ec187d142cb228810419872f411c5253191408229a72631dcb0f924a4c62f2a0a349898c300410ba3651051a85b0410821edd04508210c2d860a0d11e88309a68631db10f49874242a3a09b10a298a08415e52fd1842e8c7446ea127d18a538589c7a012bd18ed888d443d2523d18ead82e1a7ba31f0d1b288d7462f2a093492e8cba8473a33291050c4a74628aa1edc98e8c221c390e08db056d8589c10f631a09d68c540c3c4608d29968cb1442c4d22d18ef187e0c3a652cd185c28234a69a308010fce87594391928d18600878d412ea1da104e0821026ea317ad0a9a830042f5a3e5099a8c2854108123518a76873b470c12d518b838221c4aa31d5b046d8529c2c4e379090a8c54d47ca323a11728c58541081365184438236c2c4e32809528c26c464a316310b404894611b608869e28c2764172d2c51846d85eea68a325a10ead82e1c65021627046d85eec110e3b909bc8c7b0c6d0216c29dc8c21745d423ea116c848e462f5a3d91860a854d25b230c011750828645d221e35050685f043d4208409748c21746d231f950f6e49a463d2617330f998514a65230c01042e820a459231edd0fd48210249230c0117508286417520c2904204fc4618021d610ab0821024e230bb104c987274110a14850ab882dc414920a649288c51b44ac139118fce87ffc3c560c1b04ea82b543bba08fc9308c7e743d26095d0aae8514a4423162b049587acc3f661df304f98e78250230c01042082d847fc3155b0ead8576a6fc316b10ad8827e43a612be18600821042ab61d5b0aed8309c77420b609cf0c76c42b6209b104f88fb863a1216709770c76c43d26091d0f0e8ab862ce21eed0a2948b862ab61f5b0e6d8756c11b60adb061382a9c3d8e2c011ab04bd862ab61cdb0ead82b6c184e1ec7194048d862dfa1edc9eb0c7b1c3db92d618f0e8f1826ac31f0d19404958639b63a0114b0c556c3eb61d5b046d82c9c154e2dc09330c756c74c30b2705494a9863ac61e2c9930c5874143a3c618ed887a4c2dda0aed1c30c59c428a61ff30a3987e6a7f430aed0a294be8610ba2ea10fd487b72774309d919404ae8616a633a185e98514a4743085d049a829543db935a18f59829aa4b43085d0edd8309c634316c310d0cba847d4317bd0f6e4ba8613b20c189b50c754c110526a1849a85b0c177a1edc9950c756c184d22a186138589c3ab608db0a6387c9c688128a18aad8736c3ab60adb059387b1c68812721859387b1c47812b218ed887a4c2c561e2b0f5982ecc3be6159b0a758a8842f3a0b9d1710c73b429da26218b388547428a52a218ed882124289216709e10c787428a52c21847685e742d6a218104754a0863d66159a9810c7ecc3d3520218b7a827d416592fc18435856cc11d527c18ad9821aa77831d5b0a534af062e3a178899e0c568c13a523c1842e8f10415252dc1842e8264c2d260a930ad18c7066f02095290e0c264c2b460ad30f664db06598209929360c7c94758317450b384ab0639e208410a9d8f30611b61f5a9660c309c2c4e1d5b046d8529c3e4e20c18b4982a4c2b4632409ba0c264c298e0ac70ead8236c184e0b2705538530c2d260a930ad18b1026283099306138589c3ab608db0a638529c3e4e28409920c2b8c12a522418f71871f278831ee30f6e4b106186609529a20c217448830a931c20c76f43db928418b498fe04408314d304a94fe0610ba0a931bc0c738c3db927818f49829ac2b360c2d11c0c287428a53d8194c0856725b031c7d0f6e4d6062b66086b0f264e60639da1e4c94c0c53b428a531818f5987daa430315b304554fa0610861edc9740c22442ce13681842e8264c290629009540c554c12a532819e4085b0a450314db0a434f20610862c818f6e8217269031c4304a949206388638818a418254a510315450e948596241033b01042e4fc062d0a14c9054c4dc0610ba27018b618ec0628861edc9580c536442013301842e87bf43db93d01842e8264c3d8616c30e418a4063dba1f8304a9484062a8a1d29042c4b8061802085d04148e00274030adb0f634a806175208409900c2ecc2fe522018f36858fc580309930a59872cc12a538018f6e8a006108230018f6382b6c39b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd10b384bc563f3a25650e7449c563c3208989d8ac7fa42ab233158fe482462462b0c3d0eee873a25a2b1cc50f628945639e217d904e8872e2622b1d5b0a638d5827c2b0b79055c4b85610021f9d04a48c052742b16d10ad84a85639820840990ac2ecc2d3522158a918261411a52c158a6e8514c15da3ad09c0ac73ac28e60bca980ac20043f3a1e4905b4855da6fcb095313f2c7b7477cb2cb905534af963ab6155a99f2c590c7e8923e585218271429860a650f138536c3c0d29e58b86875d263cb14831142487963bda16089f72c756c298e2d509b72c24642ab126e58b838756c298e14a716008b54279cb1de304a94b396298634e58e418254a49cb2ea11c72c76a43db928e5842e8736c15b63d609fb2c20a410812f658ead8271c38f927658bad87bea76cb1d5b0b7d4ad9610021e410b20874e27acb16b30f59859ca6acb1eb30ef94959670ca1d7d0a6e4a596169e326511324859618020bc10be087ae26ccb09930b4982a4c3b4632409932cee143d9d2265861788c143a52166e9a32c246412b1246584d68755a70cb20650fce4a19617da1cf09832c26b411bd20658e7482cf416d12fa585cd89a426f4b38090fdd49e9639a20bf09dd2c7e7410ba1e9304c98240c390609530f6e8574c3c7a14530a6e82bb417ca0bb49b52c2174126a3b011fa24aa9618021f0d0bca8b5147f8a1c8310928b004128614a70e5382a9c2d4e1d5b0bad8236c29b617070bc387d6c3d0e0a35059a8e4962d820c0d045082102424b085d04c98b09412a614a705538756c11b60c2705638c822584b1c430b618309c3ab60a8705c382cd44e893fc58600821744d8a1ec306138589c3ab608db0aad82a1c170e14c7044382cd4146a16c11f62c2104114236c59f40830324d8b085d16008529c154e1d5b046d8309c158e3e810e614e31613261e430e4189d1412a53f458600822843942175893a2c2c743fe93b45977888424182a293091a2c5c1c2f2a163496a2cfbc4628a3ef114228f742528b1d5b0a634c5162e0e21459de08b0027c8b1cc7056385d6c11b617870b438c916166a0c0c9122c561c2eb60a269622cb5c429d5344584a98710c158538459de082c9a508b14c70ead85c1a408b1eb30acd89a425f0b164315844de16111208c50a294ee16169e14c90b574ce16176214890f44829925b0b085d04c98568c5201398585d88202414120a6490c2c2a8c12713e8584c985a4c152634410ad1830cc158e228584a98f21611b60aa69642c7e5c11b217969242c23042b6226690e394c21613261e33061987cb25e0b0b2704538756c29b6155b0a638bfe2460b1f9d0f498570c3b8617c30617859bc2d5e1ecf0aa287be42d0a1c79049c8a81611961eb30ea5488163b621e930ed982ecc2fe60b9b0b388514c3d0a0b4519fc4bfe63f7625d09bfcc76c43be6090b1724859c267f316b30ed987acc176609cb05cd8fae273f317a904f187de263f314c70bdd897427df30c010e6387b1c2eb60adb05bd8736c69f208409e7cc2a0c13312cf991288589a69f30c0105ac87a842ab128f98e4582a2c3d6615b30f2582d2c4ef31dd9049c4ede63e4a2b798f598272a66f3168111bcc7acc2d653d7984c287c925af3169305498568c2dc6095294bcc7b4c14c931798a5382a9c3ab608db059382b1c4e113a79842e82a4c5b8214a70f6e8756c10fa1dbb17504e1e628a628210fb54c1e616721d4b05a587acc2b66159b0ae58fae257731d290aa285a1429920b691adcc722c2d161eb305d98566c3b963eb9934887c925d731fff155c8753c3bfa084e955cc7ffc17fa1ffd0a2f4f2e62f521edc965cc236c158d34b98a7b8578c141d38b994c487c9a51731d5b0b234c2e610021db10fce87a4c2d660a730e79877cc1216088b052585aac15d617eb044d8566c3cb62c590475873ac2b661473060587e2c11560b1b0a2d82f2c6ab222d90b388561417e221d90a29878743e8a1d83041987c9439ea16590a5e85c842b7214dd0b5485a04160625e890ecc7e742e060a9905da8234c2c720c3d052687a8a45b308010fce87a4c123a1745172488d6428a61d850b8182a64176a1f41061e85a0416423e8891acc7e743b06325904194d5663b621f9d0f4982bb42dda23f117708514c2ce21d8304198b92464b31cf50b2c820b456912c598ed887a4c58923d99104c830743b3a0aed0b7688fc428a616710ec1820cc2b9a2e489eccc76c43d2608ed0ece824743c3a16710a298dfc42e0638990fd9872ac176a1f8d0bc682fc411a61e0b0a398596a7133160b052d887c417e120998400876c43d2632e91f98824743c3a2ee10b388514c6fe2170312f485a0416521dad1d248c064115614ab0e5582aac2b660bb30fd9851cc2b96171b0b058296c38962d48980cc7e74176a15b51bd4823d411a61f210fee852c43fca0bf1041582ecc141525e98400873241532144b0e2587ecc28e6160b055582fc42e820bb49974c20043b621e93149485d14178a17c50aa287d1447e216710fb18514c3b3a17031c5482ed42b6a08f50a7a8eaa474d20a010aa8825043a620bf105588302c4cd315b30b794e9a610021f9d0fff85a044b5237a9046987f7429ba1fe50b5e87f2c15fa15b3040d4dea63f3a1c5b052d82ecc3f66082b0a2587f94187a0a9892d4c7e742f320aa90e4c8537428961fdd0fd98296c11a53aa9840087e7429aa1ce50572853742d020aa90b5e4e2a610021f9d0a55872ac15560bb30fd9851cc3e16160b052d8712c17e208d3054c820f42c7222289494c76c43d2634c90b3885bb42b0a1d9d0f0e8514c2e063c289114c2d0417913c2994e482fc418160a0b0b058782c2b660bb30fd9851cc2b96171b0a25872ac2cb61f25054c82ed411a60bf9051e87a8a53931f9d0e58855443aa21f250ae5856cc2e161f8b0a2d82a6411a6083d05e44d3263f3a1e93048e8b9243b3a0aed0a298760c106616590e7a8ad2610f20abd047148d263b761cdb12484b5262dda29710ac2872c417e129498ed885d142f8a29710b384b926123a) (ReplayFast.packedGroup 6 0x8571b9e887f439860ac305598a47243fb263d042e4fbf629b61e26977ecaaf4697a1eb30ef98765c3cae14d70b6b8c3f43c56092b05d987ecc4d7930fd840087e7413aa15d50a4a82af4297a0a950b2185c3416ae16810ba087b943e8215b10eab827cc2be61fb30a3987a2c133608e90a8982e5c3dae323d055982ff43a0a1fad1b604c1f67b7a207d841285894164a269119fc8566c3d66162b156e8555a7b7b155716dec5434557a2add1cdec58ac3c56092b0f5982ecc3f661df3135ec53ac13e6383c955ec5acc3b6622bd8f5982ecc2fe6343c9a5ec2bcc2f96162b0fb5856c42baa179d0a26893b26e7b085d04828b8f43dba14c70e6382b1c3ab6175b046d8301c16f6153b05538b00448e92e3d842e8d8f6647a263d86138e8f63ab614c70f6e4c8f610ba0ac313f28b002587b0a8305cc4d0f615e61f6b1c1ecc6b42f39283d86008556c28f61d7b04208df76123234f893eec76c439b2395d192e859c247bb15190ecc4f7763be617f30f5982ecc15e617cb0b15899b43b6615b1046885d4466393add8aa8859c255bb08010a868e63245bb1db10f49853a472ba0a8b0b4587a2c2ce215b305d987ecc15961dcb0a75827cc3e4a09b10bc2874243ea6159c92aec24241361395d8ed8853a42d161e8b05d987ecc3b9609f31d2ec7c943de215b0992ec76c439b214e9054585a2c3d1615b305d987ecc2ad61dcb0a75827cc3e4a09b116ea876143a120b9d0ace8543413d9259d856087a62733b08010ed887e744cda1eb30b59877cc3cb616810b38855442b621ef304f98fdb417661fb30a5e87cf429d61e8b0ace853a43dda1fc5041989842663b08010b4082a5413aa1ed50a8682052723b296d06004a47610ba08030f6e8a5142f8d2e1d8aa88d87614621680930ec7acc743b0af30ad84a876483a2c1c990ec5dec2df60bd90fbc4b07639b214c91c324907639161e8b0f5987ecc2d663fed8ef9827cc59d937ed8f4285bb417c20bf095f6c73c412a60ae30f8e874ca5bdb1d0d05ce4d7b6176615ab1cf6c2dd43a1929ed8fb58833443db1eb305754fbb613da159c9776c77643c7136ed8e4d8266c3d6614730b59877cc2be62ced8ad889254136124ed840085d04102928ed848687c5413a920ed840a87b527edb08010b79827cc2b661fb30b8587a2c125614e9047487b5439b21f410be44a5b639420a6898b6c74c41361216d8422827443d712e6d84c98b0046889266d840082bcc16161c8b0ad8853a411d20b4114d6491b61002159b05cd87e6c3d660bb30a3982bcc16161c8b0ed987fcc2b6209b10a74823a41682249514d6c73642f9131ad9cf082e72435b1c9b17e685a6a5d5b1e93047685e743ed614eb0f5982ecc2b36169b1a56c544c3a2638ad85318a2b6124614529856cb004650120ad860e85a5418592f2d8a6387b1c3ab60adb11a44acb610ba099305018580c39852d2d8bfe8b5126a5b14730af9856c2725b155b0fad8736c3ab608db056d8309c154e1ec71e804a8b615da3c209916c7e9c3d2e08010fce8c2347b9a1e6504b282b542c561e2b17e6c7acc176614eb0bce82e74679b16ed05768d5327b9b1f9d0acb883342f3a0b9d047685bb415da354d0f59858ac3a361c9b1f46853742cfa15d504ea82b94297a2f8d0b0985fe4134520cd840087e743ed614eb0f5982ecc2d661e2b16c648d363d261fff0ee985e0a6a9b1db10f49877cc2b36262098a6c7a4c15d61eeb0f5982ecc3ed60b9b1c264a9363d26162b0f158f1363d660bb30acd853ac709b179d05ce8c13615da23809026c5e7464c20b9c97c6c20043f3a0a950a5e85a04671b15130b598f6363d661c9a96c6cfa3429ba167d1cc6c27542baa0a95057285a027d1b1ce50abe857526d1b08010fce823b429ca2c210bce855943a6a1f6b0f59874aa711b09930a6987e8a611b1db10f4982bac3dd61eb305d987dac2fe60b9b1186c5e74173a16ed0576898824a1b085d0edd853ec3fd208b90ed4826a43dba17d90b638536c11f5320d86008728411421fe9198a87562481b08010579858ac3ed609b1056a8b1242f3a0b9d05908e784172a0bf31efac56cc14552df585768cd526beb35550b7d497d63ffe1c8b0ff582da429d21ec90fbe4bbd618021cc10b6087b3275eb1db105d887db42dda16090b388d3d63c121cf0927ac2df43d9208e8947ac7e742b362a7505cd4fdd618020993122488f04164e17270ead85d6c28f614a70ed38291c45aa08410e6085b044382095304e282b8c74eb0b1d0e994a9d63d660bb30e4587bac58eb14dd1a3ac2df44729247585d88264c3906095304e282994388a16990e788564416b12bb5845987b5a676b2eb50b618309c2c4e31410ead8236c294a1d7b0a638221c6d492eb584c98290c410209530a638731c158e14d30e418756c2eb608db059382dec14f61693048c8529412b12735842e8529c154e1d5b046d8309c158e27009a9ac7d6c4a6b3c8516004e4d63aae1c570acb8235c2cae0ad7047687fe45faa179d191ac20942c4a0b25161ac9a4467f2159b0fcd87acc28e60af31feac7fcc5ba92fd58fb58ef5429d527d584d68713a77ab1eb305d985acc3be61ef316eac20043b6215b104d882d443ea2209490eac5c8c2f913ed58a6382b1c3ab608db059382a9c6cc932d58f6285d6245ab0c0104c98728411423f450eac8271469ca0918906acce543f393f55842e87c346eab3691051a49d563b621df31f8a8dfe266ab08a3046948d56152622411f2a82c9a6aab1d5b0593495563e221fd11bfc4a5563e52168098aac7fe417f21d8e9f2ac756c138d2e558e4587fac70ca1f7d0e744a95629ba1f7d112ac2bac3d661fea962ac7a143aa21f250558878e417721dd8902ac5bcc2b660b4a97cac5a14113137958b388514c2f0a2b95846287c92672b23150ff248e563d921ce89ecac7b24632a0b690edc87762732b1d0512888fc42632b1f9d0f64824e42bba1ce89b4ac76c43f3a16d10b7685bc4176a1fe50fee877743a2524958400876c42ea21d51104ac5a047e2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3864978dc2d442b61371b8af98b7524e371e930acd8796c10661452918dc2e6c2d020bb30ed94d46e3e8a1452928dc5e5c39b20b96948dc7ffc5ca9311b850e898424237084304f1871f25c3716c504a94d86e3ff20c050ba74e86e3b621f9d0e8485474136215f30a398266c409609130e89854f429c53feb8e2182c74141937eb86008727415421c550536854d247d7179505364f7ae10ba09930fe18288c397139eb86008309c144e1d5b0bad8556c12f637a304204ebae3bea17889575c7e54146932eb8f6e82ef414693ceb945c85c1a59d709510ad84d3ae29f624eb9db2853e271d70af304f987acc3f660aeb0f458bc526ed70c01135882a8414692b6b9f888974266d709110b0448dae2f2a1e349eb5c2e2414192d6b84c9824442fda34ab04a94a5ae10ba09930e218210c6fc92e6b8ad0828326cd70aeb115e87baa74d70c01042e8530c184e0a270ead85d6c2ab6147b0ebd8531c12f61d9905cc85464145217590f6e851a4108123ab85d88217439120a89050687ef43a6529ab860082ec43c7a25f30a8c876643c2209110420873c43d2209551655c2a24141934ab91f28dcac2eb61c7b04bd88f72415723790fb54fcae2cc216809795c2b1439e1372b84c98281c144e0a6504998530a465730210f454f4ae557a25330b7987bcc13e615f30ad982ecc3f661473058d853ac1256099b0bce857543a260b530fee8268a48571fb30f454e0ae122221e49415c766458023bc10f3d4ff2e65a21fe897e5c57b467e137cb8aad87d6c3ab608db0f3d8943414f621ca96e5c76ec17761d5b0bad851ec12f621cb8a8c826627d970a83044687b0a6d971f9d0fff873f459952acb8ed883074123a3add1bf04b32e2c7a14dc9a65c7e743d260bc30e464a32e3f5a24489865c76c42b6209b10aa8824242ce1274b85d8873c42d223a4a99a5c5d847fc208409ea5cebd42eb6093a9aa5c2004557a314304d84a52e2f3a0b9d10268cf343d66240c9b25c5e744f160b9c9d25c2ec410ba155b0f1d875ec298e1cf1194887b743d8a14430bac4812e3f3a1e930ae18770c1225278b8e76853b46a992b8b84f885b42671725f30599822cc104a162505928765c132e1f9d042e8795c29ae16d7046b82b5c3dae269119fc8566c17361f9b0f5982ecc28e60af30e45858ac3dd61ff30ad88b3b45baa14dd04a88215c3aae1f8505d18541464161edd0a638756c29f61eb9046487f2439d20b969905c510c2dfa200b0a6185b0c1506160d0aab873942ba9200b86138289c2c4e1d5b0bad8236c2ef61cfb0f93872e4112609e30bec497ce3b2e1e570a6b85b5c11ae0ad70fab8265c7b8628f30aab8543439ca2abd0aea894cc49e7092b0fd9827ca51e708010ed882174150633330b59826cc3b662abd0f59856cc1766160d048682bcc2c561f6b0e4d828ac2fe615b104d88590c7dc61edd1d098309c144e1d5b0bad8556c3c761d7b0a538769c2b0e15a71600896cc3daa0b2105ca87f341862159d04f8859c24b670c010fce8264c11ca16e50fee8755c3a261ed718598f64c10821e1114f287db42bda159d04a9820747a1130b385d88264c114a1ec504e2873c412a61ded19e04ccce10ba25d30b2185c347466363c9299cc4cc726709d51aa1857526267162b0f1587acc17661df30a758e0f27467170d1d098f84c184e0a270f79827cc2be61d5b0bad82ecc3f6614730aad878ec294e1da70ac3853ac1256099b160088a4c2ba925d3860082174393a160d04868590c7dc61edd1d098309c144e16270ead85d6c11b6155b0f1d875ec170e08c70a538769c12f615870bdd8b0047c260af30f79827cc2be61eb305d987ecc28e60c2b0a7587a2c1256099b114987b54162a3f9304208208413223d9305ca828343d8a09c504e6852727f2708010620878442d023593042b87e1414520b989ec9c264428d217589ac9c2004180208210b908210449ea1e1105cb827f43b52082905cc87a943fd1229384008300417621f9d04c98239413ca16e50fee85a043aae1d13041087b5c10821e1114f287db42bda1ded0ace8254c39e2081d0ae28f4227c2715b104d8825442fa222e29d09c300410ba1cc3056185bf42b7a16a50ed28b0043dae14a70e5382a9c3ab6175b046d879ec16f61f5b0bac8264410821e1105cc828a410ae0b231b768744a7dc714c705638756c11b60c2705538b004158522e384008c28c5cc61ed50ba085a04146216310a2b82d5c398a08690ff18e58c3ab60c27056187e9458021cf913b28729a72c7177b0b7d873e415f20a0505ec4b98e2c56092b0f5987ecc3be61e9b16768215c3f0a23a306138289c3ab6175b0aad825ec774637a385148784417313ba386008a88c12aa084091d1c217439860ac304de85bf42b7a16a50fd28b0043dae14a70e5382a9c3a261d5b0bad8236c2c4614fb0f7d87dec39721cf90bec4c28e10020c01042e82c5416421681062085d4410ae2a230e6182b0c2b7a16a516008729c154e175b046d82dec3eb626238bac8264410812a2386008309c2c4e1d5b046d8556c3db6147b0ebd8776c2f76084104c8851a42eb20ba10a5287d8413fa320c9ee1c20043b621f9d0a6e82bac2dd61eeb0af587acc2b660bb30a3982bcc2f96162b051585fcc10e615b104d88b754687a150d0486893b43daa0b210b4082e542aa233438618859c246871f9d044f85a7c29b935438400856c41362174118a1c2c842d0121438fce825742aba1d5d05ae878f428ba1e970fab8265c56061c6517418b6f43b2e1e570a6b85b5c10ba155705418bbf42c1a164311fe48e0e18020bb10f088244410821cf104c882a24141a1da10bac4ba0e104a1625059289a4440fa33f90acd87e6c2e6a0a830f59851cc15e617cb0b1587fcc2b622dd512768bff42ba92b03983e85cd415063ffd041285894164a269119fc8566c3f361eb30a3982bcc2f96162b0ff9856c45baa24ed0aea858343b2e1e570a6b85b5c2c863dfc9ffecbbf45ffb160d0ecb8795c29ae16d70b218b8f247fb263d05614f7f659da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d305e987c942b3a1585047687c0c182214989da7c20043b621f9d162782a042f223a1d0f5982bac29ba36bb0a74872f4636e15129b27c537428a61eeb05d982e6a649f1f9d0fb58bd6c29d52c4f840087e743d2638370f32825943aca16e70f8087574436e09231a7b8a83c611e368f0ace87dac29d61eb305d98566c2d3614531747c5f4c2a25368f8ed887a4c3fa614530acd87e6c3d6614730fd587fcc3c9a288f85a8859c2611f1e93148785674461e151305e98514c6fe23b790acd48c3e3936169b0f5982ecc6a9a1dcb16f84a43e3b621f6b0e7587acc28e61df305e58e83e5be216709507c76c43d2617b1157b89bdc3d66088b05258566c6a9a14530ace853ac39d60bb30a3987bcc2d16169b05e5873a429d215130f928774c3cc60b1904d887aa412120a58937bc7dac6862159c957bc76c43d261f0904628e1e42b3934f78f49873b411da1c4d1bbb8514c7eef261d0acd4bdde2e8a1ea89bbbc76c43d2631b70a8982f4c2fa61dd30f318a5dc2ce2261d0ef94a5de42ee2e770a74485de74ee1ce9173bc7a2c3f6609f30ad84e9de4c3a088b052587aa450ee1f250ee582ecc3de615b0943bc76c43ffe0b19052c82424112209b10f79827cc17661fb30ad5853ac12560b9d0f6a87432536f148304e94c6de6a5a099a90dbc76c43d261fff0e898726c1536169b0f4d8266c3d6615b305d987ecc28e61df304458292c2b36086b0ee5856ac29d61e8b0495857cc2c9a1ce90a7487b5439da14ed047689e2c2ce2145305ce8231413621f2504188242416321ea9052c8760c3a1938378400876c43f3a1e930fff8a55c6d7614e9115d872f4115208bd0b94852a429c20ae104388544c39360a9b0b4d8266c3d6615b305d9851cc39e61ecb0acd8796c3f161e1b0ee5853ac2be623570ac98955c11da1f030e4c82f1472ae083291abc7a4c28a614c50ec287c924aaf159d1cabc287462d929578fce8537415d61eb305798726c3a263bbb0e26856c264af1f9d0fae823743e2e1c771fad4915e618e20570f8b871dc6c8d20578400876c43f3a1e931c8b82a042f2208510a2887804554e1c9b054d87a6c3d6615b30fd982bac2b361e5b0b8582d2c3f96086b0f45824ac39d214e91d5385534129a0c3d0a76823b429ba17c90a2985f94157a1cbd045e854e413aa0bc5054e820ca722f08010ed887e743d2622a70a40873842dc216010e8087ec410e22aa70e4d82a6c2d361e9b04cd87acc2b660bb30fd9851cc11161e4b0f6585aac3b560aeb0acd8796c2e160b4b056587f2c10d61dcb0ad5853ac3d16092b0af9873a429d23aa71433853b411da1453193385174157a1cbd0454822f42f921dd918b382a743fa60a1d04ea87c9469a217e5061c8553262cf1fff05ce820cc15ea0bc50e86854e4289a1ed49933c7e7429ba1ec90bc287c943e8a0b450f544a19e3f3a159d15d385374187a164d0e4682f3413612ba78fce87a4c28ba08a90b9485f245d4e1fd3050e87c9469a20c3904a64ba9e3d2614530a628f5e2754f1d2310ea4aa9e3a261d231a0348a9e3f3a34871f9387acc39161c9b0a748544c397a3e7a9f93c7a4c2d661df30ed582bac2b3637c71a938744c718e28ac9a93c20041536169b0f4d856cc17661fb30435853ac3d16159d0e74853a4684e16810a54885ea684f08010f4982d043e821e4d0ea687234124623809be3c20043b621f9d0f49873b429da16710a2982314718e0a9b0b4d87a6c2b660bb30fd982b2c3b961e8b0f92873a429d217850f648d31e2d9230db0a6e4e31e2a260a631f3d4c31e3d26148f170a8722c1516168b0f4587acc2b660bb30fd98566c15961dcb0a7587a6c2a261d13049185c8c45f53647840087e74690e277b0aae8daec39d214e90e5e852a4117a15130e4d82a6c2d361eb30ad982ecc2d661df30ed58566c10d614eb0b4082d043e8226870ace879343a9a1c8d04918c46a4d0f1db10e76853b44f1616711308823144e3534878400876c43f3a1e930f3287594153e15010b2e8d01c39360a9b0b4d87a6c3d6615b305d987ecc3be6159b0b85821ac3b961e8b0e7485f242e46154d0b26827c4187214ed1bdd4d01e3d2615130e898248c2e4639fb0be4873a439160a8b0b4587acc2b660bb30acd82b2c3b9614eb117d4e7ee3d260b0b0b8587c2c3d6615b305d98566c2b9608eb0b6588bee28a617d305e987c942b3a1ced0bc24a3ee187a09c9107dc7b542e42168097bdc200466f61db093bdc7e7442f60a5d112d4cdee2b3a094d0b2685d042f920ad1061c859c43e121f2490bdcd56c7cf71db10fce87a4c3a263bbb0e918248c2e461ced0a6e82bac3dd61eb305d98732c139617f305cd8de526f77167115ca8514a77771f9d0f498544c3a261d2304918537415d61eeb0f5982ecc3ed60b9b19d0856726d771e8b125d87ecc12461e9b0e8948aee3f3a14e91e1d872f4671924bb8f498722c3d161eb30fd98566c3d36145305318544a7677089504ea4acee3d4e3790999dc23b42a1a179c9e9dccc046f212d3b8a3d875ec6dc9253b8fce8722c3d161eb30fd982bac3d36204b0a6e498ee3a460ac9151dc744c46561ce8911dc761428a53c3b926d82002587708010fce82bcc3916266d1f2d826c42b621ce90a6e8748416822bdb8af585a0428e608729eedc7e747cb61eb30b59877cc5baa09f30af987ecc28e61e8b04cd88d6a75b71c8b0f4587acc3f6616b3166dc77cc13e62dd4926dc73a429d21cc9186dc52a42d0120db8a5e87b527eb7155d112d4bd6e3d660bb3057585a2c2d3614dd11adc996c29d13d5b8e918744c6ab71c9b04cd87acc28e616b30ef98dc6a7cb71f9d0e4d899b44cb71cbd0a894e96e2b3a14dd192dc87b43ed5225b8fce8ce6c3d660af30e4d8812c29ba1eeb0af582ecc28e63b9a9bcdc7e743ffe2a549dcdc5fcc10e62dd499cdc7e742d661df305758b75429ba15f310258c66e28e6099a90cdc75ac16d61eb30ad982bcc13660bf316ea4ca6e3ea22484914dc7e7452361eb30b59877cc15d62dd50a6e827cc4856) (ReplayFast.packedGroup 6 0x9f30f59856cc3f6608cb057582d2c3d16319522d085374b0c3153d059e871e290c308010ad8826c42ea2361ca030c7e742d6609b3043987acc2b6614730e458752c299615eb18ca85374115214e90a9e871e2874308d72d505f6863ffe45a10fbe87fac14361eb30fd98ffb28b4308010a74873a43e5216c90b405c6862f161f8b0f59856cc2d661df30b798b3b29d43085d16c28e1043e2566a18b61897fc3d857aa18f598292ab54308010ed8932842f221f910e3b89a442b361eb3057987ac2994352c10bd09bc843dad64a18600876ec2e0e0c190a9a824d43b422e50a850c556c39b61d5b056d87b1c4b416f2184c9851b4b2420a170f0b856dc3c1e0b3f05299ab0467f216c30f61914849a421d5b34109e4829a43155b0a638d1044a626080a290c7414f2433a490f275648610021db135108238439c20ae10a338539c3e2e6ac113488566c3b361eb30ad985e2c2c964b80b510c264ccf820ae70f1b82bdc103e165319fc9ab04a8421d05321055086884264219d2485e3a884316c30f619ee04d0430c01042e876ec2e0e1fc7050c830644d6209350bde876845c021682b3e0dbe043f3a1e930f02874142a0a51c1046e8570c3b8617c305a785abc2cde3a490b59826cc3d6615b30ea58532c127215690e3c5470610021f9d13488cfe42b361eb30ea58746ce5821e490ea487974430a1f76b560c309c57ca4580b960ce924172d52c1860082ec48a821c510f2885dc43ee214670aeb859dc12e2097713488cfe428da159b0fcd87acc28e60af30ff995d042a0a2ced0feb55d0613261c9d187f85b0c3d863e85059385c9c3ab6175b0a638529c148e1f471bc88b614399a0ad30ff65150615ae5e40bca0cc3fc2d863e8505938229c3ab614db0a638521c53615e4185d889a446b7233f90acd8766c1736179b0fcd87acc2b660bb30fd9851cc15e6178b0be587cac2c96166b05d582e2c2e561ff30a469ae0411c208f10a788799c2d2e146d2bc09be0661fe16c323c08fa12af031505167685d9a8f030b273dc0c756c298e3280b5c0c7e9ca3014b8184c985b0c3d861e830481829644afe1d670ab38290c3906273504a951606184e16270ead8236c298e088730405460685024a810f479fa0610021db11676826c42b6209af0502825bcf5030a3104189aa0675ba1680a540c74142a0a2e153140cb3b410ad4281a98087d5ce10214c70ead8309c164e16c315da851b47d0a1693057b99802e103408115da54206186209b0b040c8544180140818a368ca042c4e30ff046d87c9c1526270911e08718c3b5e1cef0a989cc062c3a162ca980c76c42ce21f5705d88264c3dae146d11ff85214390a0af70b29944042c4e08db0f9395802a20316c30f6187a0c12067a010a638756c164e56018b499980617462ced0a975e80668820b270b938229c3ab6175b0a6d8556c2df608270fdd8521c57fe1f6f1e309a0042f1e2b6b0b415a00610ba39ff0b0c8dc043dba1dcf0ede85ef428b21f790e94876ba57ff085d060a8cbaa47ff30ff0b618fa14622a0b2692ffc720c52d539ff8fce8b3fc547e1fe10e9a82a643b6a0bdd12f84ebfe2906296a957fc300410ba0c2916484f3fe3a521458967fcf1843fc21e0d05da897a441a930ff98a08b42445423ee297bfc7e743a522bb905b48576417ba1c790a9e853725aff146d18bc4d5fe4fca085c92bfc20043b6214e105708726242ff1e930ae582a6c5d1e1f24933fc7e742b360b9b0f5982ecc39161eeb151f853a439d21d670b948d7c240ff2a3f05d98772a5f7f0ac90e744defe3f3a1e9305a98788c74b533bf8400876c43936099b0f59851cc2d661df30af9859c42b6209b11b5fc554464a126bf8fce87a4c39161e8b0f5987ecc15d6159b0f4d8514c3a2615130f118fcfe12c614dc979fc7a4c28a6159b0f598746c393609a30e894f4fe39d20ac9189f4d4fe2b3a1513040e8718c3a65313f840087e7439d214e90e6485ca4165238de951fc76cc2d161eeb1e1fc73a41592289e9a1fc2174132635df04a98f4ec14861cc7056385b0c2eb608db0ade856ec16f60a7b1bee859a26bbf0aa7046d82b1c6602273498efc290c5a761d5b061385b0c66021cc7056385d6c11b60b7b053d8246451bd24df84108210271bf2bdb0a6e4a37e14861558986fc76c410e217b118af876143e4a15cb0ee5856cc17661f730f7985a2c39d21cc90a648e85262bf345f0f928572c3b9615b305d982c6c2d16169b0e748744c2992279e9a2fc2a142d0a3b9f0f598722c3a361c9b0e748744c4f3f0ac904d14ee7e3d2616b304858562c14960aeb0acd8d53428a6159d05ce87db42c1a209f054d87a6c133615b30fd9851cc3ee61e8b0af9873a439923a14944fc7e74787614dc904fc20043f3a1e930a898744c38c616630ee98798c14c616231a97854a4643e15010b2e8268c16361f1b0ad9851cc2de614f31d0a4c87e10020c010fce8217429ba0ac90fee85f7439d20a8b0ad9871cc3f16156b04f6872d42a1a14990f0c87e64165208890b4085f44188208c104a8893bc59de0b490fa4823dc29ee16b905028d3aa59df396f19b7895ba49df0c01042e82d942eca1f650b0f8247c2a3e16cd0bd68b6bc388d336f860082ec42ca21fd71737830da4adf14d713374e5be10ba0993051187abc3cde2e6f8502893ac465d266f860082ec410ba27af04f0857842bce17670fb38205c140a179511978756c170e14c71b6249ebe715e35af0ead854bc3b5e0a0511974b6be5172172c9ad7ce2bc3ab60abb0a7d8309c2c520857119785ae4174a1fa5050285ebc2fb208fb0a6d85b1c660235609c57c300410ba155b0a638271c10821edd04ab8cc0414aa08430e3e48cbe157614fb0b1487ae26a5f1db10a7482a2c3d1615b30fd987e2c2ad60b1b04f9827b413461cb50a5a82b2429321e1912ae85962705f08010fce87a4c3ffe2457131d8c95c769e1e490aa48299c12022e150e4582a2c2d161e8b0f59856cc17661fb30acd855cc3f161e1b0ee5853ac3d3615130e898248c28a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8985cd89a4468796b898400876c43d261df305758566cd96226910bce82e74d31216710f76877c428a61fd32f445a62610021db10f4985ec43e12354d0fa997a263e4a35b90ee5969c439d15689840087dac29d61eb305d985acc15d6168b0f159b2c42baa67090e7487d042d014c89a938959c43ed614eb0f5982ecc2d661ef30f15827542baa1ff91aa150226c61252712b3887dac43da6908bb84c5394b16157098a648be52ce1308010b45878ac29d2172104ea52c26290617ed0eba54c262a8a3cfeb184db024d96269093a84877cc8a1253f0ba84d0824ec12159b2284c2b943d66162b0aea5a4263f3a1f6b0a7587acc176616b30f159782655ba15d50e7285372ec13080121048566c17361eb305d98722c2f96162b0ed99e0242d0142098ed887a4c4d22230cb604c7bac611a740985d98be92a813170d0aab590263b622e210f495e02610021db10fce87a4c2baa09d5054a85c8429d21f690a92830f4173a179d0a6e87bac611a0bb3040a82e6c5c4173f18a8e859c2a7e308010fce877cc2fe61eb305d98722c2c561db30f7585a04d96215d504ea82a542e427470a8f8c200496e25671217895bc489e21df33d7885fcaade308010acd82e6cf5e31eb305d9858ac3b661eeb0b409b2c4767542f1bfb8913c42b360b9b0f5982ecc2c561eeb2c78513c64d2270f10bce563c6d96260f104f285752e1e32691177082e72c1e31f9d3658972c2fee31f9d0ef985fcc3d660bb30b1587bacd96215d514768279429b94b71840087e743ed614eb0f5982ecc2d660aeb0f159b2c42baa09d5147682254b2e314dd04f285a0292e31db10b59876cc3d660bb30fb585fcc2f3a0b9d0b7688dc2ace31db10f49825b42ada099cad38c7d0417661e2b0aea5c9c617e21670a938c76c43d26096d0ab6828fc133a325b36585d1c629ba0c3d0fb4591c661fe53910b61982c46f216871843695ec4294e357f0ead87b8c74c17fb1845990ac43e4a2b7905755dec67dca1706abd8c21b4a72223c11c5c8f4eab7631cdb1d009df42976308010fce85acc15d614dd0a5482af42d021f510f72956c62b6224f30f6a516c6100217210e9087b5449e609b0b8d8c200428b20a590e9087242fd6309b10ad88748416821680bb58c7a2c13161fb30a39827cc2a563932b558c7e743916162b0e74830f42ba942b199c487e72f9636cb10aea572c651da14dcb658d02c43f394cb18579858ac726554b1ac3087e72c9631f6b2f98853aaf16315191124562c611da164cb458d4e4461fe16c31e80982c6708a3e84a058c2df412fa14dcaf98c7acc176616b30f799e4c2ae631f9d0564873a413ba0898ad98c2ca42d016b318476957429663433104ef87a3c3b7e2c34a198c21b415ae7a30ae98c76c42d661db30f5982ecc15e617f33a185e4c6100215b104d887d4464a171318f18829e2a2630c270b138756c11b614c70bdd918c29c631feb050d87acc3f662cdaa318cfc44dba17a318ed88cfe44d22159b0fcd87acc28e60af30ff9910c43fee0c0f3a18c56c413620c311447510c610021db10ad8826c45baa1f5f0b18830c4d501403184c98768c2e2609530fc1871f2efa3155b0fad8756c11b60c2705538de42d7a350a112d08756c294e37910b138236c2f766dd197508abfc143175d19e5c82172aba31e0d060e826728ba308010ed891144fda272d10bc8851c43b6e1c772af05fb463b621c71048b87c5c2fce0a971348854142b360b670f5982344743972d18ed887a4ce9a21f050e7b87bbc2fde4e61060f5d34689a21e8f0e8299c4289a31f9d27a88717412ba0abf0e6f878143a0a15050e378253c86a214aea7a8c7e748ca21e050e8285414bbc27551052e855742dbe0b4f0b5790d4611a2241d0ad89f68446f20af2baa8ccfe44d22159b0fcd87acc28e60af30ff9921845baa1f2eb0a8c5b0c75fe1ec2bf28c300410ba0c270b138756c11b6155b3e28519463b7e33f913488566c3f361eb30a3982bcc3fe67e80be28c531c110e1535049a828543dba0a55042051146bf2209df060f82a5c3cee1e8f0edf82afc586940518b61892043d855f91bf7091784bdc27e9129c89aa44172214670aeb858dc2f6e167731c854e46f9c20992b1c8ccfe44d22159b0fcd87acc28e60af30ff990a42cb2346910f618309c2c4e22a10ead8236c7dc614a70f939ad82fd2308e10e338799c39ce15170a4b8b0d43fcd469198a08520c52d616c2b548cfc44f9221f27046d98a462c4e3560a148cb7543aad7c918b4982a4c2c461c6332f08309c2c4e22a118a08756c11b614a7044388f04d6c27d612d889dc4411ce1cf736885dc46ce221fa7368859c463a1e148f1adc8b852b62308010ed885e443f220851041b85f5c14f22a050a9c5b4463b621e93330885acc3d660af3208887c143dde17ef05c7824bc80c215aea088db04413621e31041887f7c17be220504575984610020c01042e8b8f43f7a0a350b6082104104216813df093044d8231c6f2ef053046b02216af0a5787cbc4d221f511fbb560463f3a1e930ba89218415e616f30f59856cc2b360b4b0a9c82ce42f8616c904a789a42f7c31db10f4987c1411de092f0ad787d4490c27de1902a854e2bbc31e2f0b37821bc11a255e19fbb89a42cbc37ae1042e5178610ba155b0e6d8756c15b60c27059387b1c488216c2bf70d8b84bdc317050a73828dc15ee09ef040f8b0d429dd7ae19c2085b0ab5c30c0117508286418521da1042058b86132670e13e70c531c158e1d5b046d8309c164e0aa70b6187b0c2d260a930a698b102e1c3085d3bb087c9c114e08db0a6d8589c290e26a0bbb0c2a4c68827b61167c85b0af6c3085d31b0824d2d6c3085d04c985a4c86c20a92b1b0c7ef43db943618ed18c702fac33309042e575863f3a14c915dc8a46c3c3209dd17ca515863d1a416128b056586732a64a10ead8531cc2c151618fff8735ac2c32cb13040505862cae6e60bf30ce6543a0a7940b730c715c87414e618e8282e3c3f3a1e050a82856bc125e4061243082bcc2de6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b3057587f2c3d16092b3658873a429d2427930cc827242d0142798fce92ec429ba5059198e531e6150a787905418291488f3296b171e5e1e618020bb1042e8264c2f2e1edd0a638731c158e1d5b0bad8236c17f60c27058385e1c174e0aa730a8829f4547e0bb30bf98762c10961dcb0f92906e4108a14450e788254c52d6168904c4828343a6615a130dcc74b42aa941b985d88215c299256b90e7887824c67156b98ed882bc42c8a1671173685d1412062714b95cd10e418020bb1042e82544ca7208570f6e8531c158e1d5b046d828ec3cf60bfb061382a9cc2a20a7d239c829942fe21dd13dac87b043b822c3d0bcb51ce617620c090e7887824c6720a8305228b9b2c67309930bcb8791438a615532eac8590ce8b21f96b29cd28e415061f850ad882bcc13e61eb30fd982bac3d166cb10e748232410ba1edd171e8531c52d61d5b0ed1853ec29714a398bcb887f4c2a20a7d0ad882bcc13e61eb30fd985acc15d61e8b1e1f510e610ba62d9042b94b642f2e263d0f499854459020a7d0a638731c158e2a3f0ead85d6c11b60bb30a7d822ec174e0aa70ee5853ac173671d90ad29fd6439721e4305d182c4cbab21d570e998574c103a3d80b8ecc2ec413260a65054282114288a1f250e788254c52d6089d0bc4874cc2b2216e30fcb8551428ad52d985419e362c5b321fd30a8829f4f6b25e59120e85e5c29d2172910a187e5af1b31f853fac5636611b60a7b048c5236613261f3b0a5385e24113a0952bfacc87f459020ac30a638a5ac3ab61da30a7d872e2f6b32a1d2f2c56d663c0a15050a2b8215cbcb2097d04548907429d15d59842e8264c3dba2e3d18f282b1acab30c070ead8531c590159598aa2874a43e4a35b90a748272c43da6cb0bf2cce9d438d95e598fce8907458ea7659857587bac2bd61eb305d9851cc15e617f304398b3b2a4b31585312cc73b417e142598bf98eb046b715c598a9d8236c158e2c80ba2cc76c43d262a3f133f82ecc28a617f30ee587d14741d5059840087e743d16092b0a74873a4157a1f410f6a55e663b620af30fb59cba2f73308010ed887a4c1516168b0f45890742b660bb30fd987dcc29d609f30ace856c413622dd50e84874842c6216d13db487472c3331f9d0a74873a4187a45b0b74cc20043b620a0104e48279439d21c8b054587a2ca2321eb30ad987ecc3be60c2b0e39827cc172a40e919a1826c2c93308010ed887a4cea32097d365882bac2dd61eeb0af587acc2b660bb30a3982bcc391609cb04b58522c2fe608730ad88b754168209f105b4859c413da60e90fa987c92ea3308010fce8f70ccc320abd288c873a43e820b412ad85446610021e8b04c587ecc28e609f30a95856c4ac3317410f6a598663b6214e912368f77439161e8b120e87acc3f66399d0b59827cc1362150913ee88b72a83316b3320cc2a2c3d1615b30fd987dcc13e668e8b80cc20043f3a1e93277482524291e09010b808797416ba30150f478722c1516168b0f458262c2efa382f0f59856cc17661fb30a39830ac2b361fcb0a7587a6c2a5608150e898544c3daa0b950b3185f3428a60b530ace53ba6e65243690f6b55ba63d261e85056887c9416721fd30a5189842e5d3159d0ad8826c42aa23ee0be74c2bac3dd615eb0f5982ecc28e61773057985fcc10e668e98ed8856c459da2dd515c5583a63a8a2f76a074c76c413e215f104605bda63b621e93054e873b429da37850b385eda63fa6395cadb4c76c43d26145304f685f4c3be21f24a1b4c20043f3a177d1c179c1a4b0d25e690e74853a4107a09c90e898726c3d361eb30fd985acc125620faaf34c76c43d261c8b054585a2c3d161eb30ad982ecc3f66159b0ab58772c29d61e9b0e898544c3c46145305e985f4c2b3a1f250ef8827b2b0d31f9d061e87f74547570698fce8c93ce35214e93ad499ea4295249290a6e887b42f9567a9840087e74b95216810b59821cc3d6614730be58726c2bd608150a898836c29b975a98fce858ac12561eb30fd982bac3d36265b0a6e5c6a63b621e930e4585a2c3d16253b0f5982ecc3f6624bb0eb58772c3d3615930e8989afce553175305a987c942b3a1f090e8e572a63f3a58a90e7487a2c4a761fb30e5e87a6c2a2558a9840087e742d921f410f6a82af429ba0aeb0b7587acc2b661d1b0e4d828ac3a26151305ca8268c2f9a37beb994c7e7414ba155d0edf894ec2efa204b0e74853a43936099b0f59851cc2d6615f33094524a610020a010b90883b2c2537eb10400504a6737a0ad4bf14c20043b6270290e4082a042f221db70e3b9c8a2f453333b0476853946b0208eab914c7e743ff215b10579827cc3d661fb3057587a2c12566cb10e74853a42baa09d5061e9de22e05316573ee48583c3a1e148f0ffc9df22df931e930ea985a8aef932e150e4585a2c3d161eb305d987ecc3be6159b0a75827cc4d22383cbee4c2b5cd5915dc9b2e4876c2db93354b056a537263f5a6470bae4cccec5f827708b2e4c77cc14d656c90b38567263aa251c8b4e4c236c3e4d49c98b8a83074185951c9bef0856c2c39309f104f650726100216b3053585a042c621c950f1655b2618627300b364c9f042de546c98e7682d4412995ac98e8e82672d59308d7264491322e59315250412858944d2235b90acd82e6c3d660bb30b1587bac809144c98ffc93522f1930801050087b942baa0ad504be9b2c4172a3df50b7557d262d661db30f5982ecc3ed6674985cd85e74c8120b9cada4c566c29d65d48a5a4c2bac3dd61eb305d987dacfa930b9b2ea4c5e7492920b9ca6a4d5a24e8927e4935c487acc3916162b2bc49012292931db10f49828742c3a2ae0a0a4c998472c57e49840094fc42d027a49365882bac3dd61eb330245e926ce120bb305cd89a442f3a0b9d11089f12284930ad90fcb5f12690920800ae24c76c42be21df1054c5d1262d6608730f59851cc3916162b0af590122909309d50b909dac429d1604985d99ee2280931f9d36589aac429d209d53bc4c2af429b957898f7582ecc2fe6) (ReplayFast.packedGroup 6 0x6dd58e898544c164615630a6e59756397a14dca2eac7fe4eaa979d58ed1852e2b3ab1c690e7c5a75610021e93316a9fb5428a61cd1118d5fb5610021e933baa828743bc2231b0a2959b562b3a1f6b0f5982bac2b36271b0a6e8260c28a562d58ed89b5543d257cd58400876c42b3a1f6b0f5985acc3be668d50b4085c442ce168d5a1aa876c291ab1d730525872442cb160d586038781c3ab614db0a538789c5cd977558ed887a4c143a161d0a298566c3f361eb30a398202c3fe67270a1aac77cc12165d558444859c2daab0a1d0b0e8e182eaab16573caa555562b6209510f5c515562c461d12bcaac235cd4a959558e8487472d2ab08010b598292c2d020b290e2c5055617620c2705138756c2eb61e3b0a3d825ec39e215190e2287662d4ab1c570f4b98952e4ab324f38d454956288a2fcab12ade654104a16250bab93152d8ab1c4505cc53156ce220ad7282a551563cf6097b0ead85d6c298e0a2716408210c1585505593488d6e467f2159b05cd85e6c3d660bb30fd982c2c2c561eeb3658873a429d21fa729cac7e74547e559526ca85374a0b217c8a6cac200451f61f9caacac200451ea16c9186d5e6563b2e5194accac7a4cee2a151d111d87c92a32b1e570fff9d45439ad7e958f759b2c4547d6e95b20c9ee629d2b0af30e4596852ad2b2057131d9ca547bb62956ad4ac299439721d790bec5ca563b621f9d0b428a8fc29920bb30e7485fcc3a161dcb0a7582e6c39160a8b1adc9dc543d6615b30b3882bac16961ced0a6e95ba42b3977158ed88542416121f0937b485672b62b08010ed887a4c2a12167104f8855442b3a16810fe9858c43a3975158fd39e452aa2b5e6917df594562ee60af31d0a5e4563b621e93250a825b42ada160f0a9f856743ed614eb0f5982ecc2d660aeb0f7985a2cd9625a158a74984a439d14a15842e8264ce0320ab33a6287294134a0ba5056c87b64849216d70a6b8219c132e1f57052b82b5c2aae15970bcb91194baca085726f2856143b0a6b850ae99e7143eda7de51abf8254c3b4609d31d1e8269afbcb085d04c98520c6fc94de58ed8965648d8a14570bd89a7942aa676e4b4f2c7a4ce8b26cb1057587bac3d660bb304e582e6c6a361f24bb72c2174132678e5151f9d16417661eed0a7585674103a296b0f6e8731c158e175b046d82e9c154e09530b71874caf1cb08010f499b2c415d616eb0f75857ac3d6615b305d9851cc15e609cb0fb582dac2fe60b9b043987c943e8a14530f76856743a3a57991528575963b621e930fff853242d0a2bb9236285ec4ccca0b7d365882bac13d61eb30fd98752c2c3648650aa587c0c3aa62778b332c76c43d262a3f1e9f9d16417661c8b05458a3e410961eb30ad98754c15321e4b05a585bc45dd944658f1e85bf410865fa526c2521963916178b04e582da4ae1217990f9257e96176209930e4e9df14ea4a49a50e78878ec1276153b0ead85d6c11b61d47061382c9c174e0ac704619ad84290620f104a98738c11260ba30e365269613261e093c528230c184e0a270b138756c2eb608db0bbd8769c39f61f2730c28254c2aa61da33a2c8224cd96209e305758515c2fb21eb30e94852e439163570bc52c264c393a148304a98574c39c6089d35c2874ccb2b21da705d385e9c28ae1d5b0bad8236c3a8e0b2704238251c11260a9305d182a3438da16550b98822b2ea4b1db105d88529c3d4e1d5b056d853ec184e0b270e9d8230c39e209030f049e094d9620aeb0f75857ac3d660bb30a3982bcc2f1617f304398b7542b6216710eab825443de216f105d187ae411920a98bc12ca8fce8b20bb30ec28716cb2b246c50a2b87bb413c608d30b118224aef8b0af1236287614d70a79c5054e82004fb8a0b7d36589f3a414026498bee2ca8fc7a7e3dc3374c82ecc391617f30f5995062f38b41c536588a8fce8b20bb30a8e853ac2b3941c58ed882bac3dd61eb305d987dac2fe673f10ace51b163b6252c536588a8fc7a7e0bb3212c54b163b620aeb0f7587acc176609cb0bf989b02e98b0bb104c9872742dae14d704338265c3eae0a57056b8555c2b2e5b5920c2878f42dfa084330a88309c144e16270f138756c2eb608db0a6d878ec28f60b870a538769c12f615a70ba387c9c3c0e5d8526c299644f88a0a652b22873c4daf217f104a98802c39c60ba33f2c55916176209930e4e88eac39120a8904a98283429062fcb0b2a871b2f88b0bb1042e8264ce08a1cf10ae2856241712095305068768c3f7a0892b822c264cdaf209530ae985b14138a14570fcb85464b2b26b850bcb82a0c12221d98b5c2c7a4c3b0a145305cd899fc870b0bb30f759b2c2bb0b08a53cc293616bcb20856bac2c264c12a614630e718224af30b0bb104c982114288a1cf104a998616113a3d08a0c2d716451ca655928fc9c2142b4a08a5263c821743dba14c70e6382b1c2d8e1d5b0bad8236c29b60c27045d82e9c154e08fb30a882f6414fa1f8538ec881fc2f2d70858ed882ec410ba1e930f6e8531c398e0ac70b638756c2eb608db0a6d879ec29f60c2704d385e1c174e0a7b0553823ecc2a217d905ec829f4b00a090305418790c2f2e5d59151f8574c2d8a16e305d9829943a6617f30ec58212c29d60b9b040e8227428a6159d0e78876143dda14ed0bf893de42ce21d570ba282e8c3c321eb9046482262b00b0801060082ec45c7a44790b218554c3b462fcb0fcb8546413a61d570bf6873c43c120ac53a2c829942f2e1c8905448766413321e110a3a823241082080d0e7482084162a1e55288c82d5cba621680a8fcda5e4128a08a505d88217413261edd0a6382b1c3ab608db0f3d8309c134e0a7b05539854414fa4f790e7887824158a1ec50ae28515c3f2e09532eac874a42aa61e830a749d16439161eb30ac58292c2c321458a7bcc7a4c132655790bcb8a8fc17661dcb05cd87c942d0a1d85042b8514c2ba6095336bcc520c3b4617ed04e9555e6150609110ecc8b8f42c861518b4bcc2004e57217d104d882bcc2de609f30f59856cc3f66))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166d1b7682b343a2617230eab5da7618020bb1042e8264c3d860c2705138589c3c4e1d5b0bad8236c29b61e3b0ffd82e1c298e14a70ac385eec3c0e1fe9050c85b04298229e50f6e8210c28fa17a90ed482834d63a39850e7882274151242ad04a95ac76176209930a9982e243b89631d8e2487c9467f21dcb16b8921829a3b691d3a8ec72cc580214a70ead8309cb23b296b3a265a47618020bb1042e94fb4bbda164304c8856447dc6744d04208715c3f4e1e97046b85d5c15ae16570aab8565cce5a0c2705138589c3c4e1d5b0bad8236c29b61e3b0ac385eec3c0e1cf10b089ffb48fda0ac112725ffb63a0a09050f6b8215c11666f6d0b3e94eb28fdb0c010ff4828643cb216c11cc28a792a7db1cdb17b082b6c3d8e672caef6c3004d2da700d3a26900343d861d5b042185fd4398e0a7d05fe82aec3b760c0704838261c134e44790bad8715c3f4e1e97046b85d5c15ae16570aab8565c3dae0c3b04599f5b4deda44ed042087a84114217e8a276c3004176209930f40876442b121c89053287b4c2aea15c10b3a5bdb62df209050b028712410ae14571b769bf52b6db0c0104c985fa414ca14c10b6087b4c53c97d6d86009d5b4138217c104ba5d5b6d45a09290bf6859145f9615150b3a5a5b618020c2705138589c3c4e1d5b0bad8236c29b61c570fd387a5c11ae1757056b8595c2aae1597041d8531c294e1da70b5d85fec2b0e17bb0f0399cb49b5a686d042082284f659686d860082ec410ba09930f40827042f820c290ec88a7943dba08570f388562439121e3d29d6829943da61e44a9d6c7e742df21d050b0287b5c389260aca6d6c300417624f2d0420876442b121d890e448b20410861f9d042e8264c3c7a54ad0bd4821f428ae1d3304a990ab4143216f90e82824143dae1c4920568215a855b0c0104c9853042d821ee914bc8a792a95b1f9d0ff4871242df21d050482858143dae08573056c515c815b76591b76822ccc81a14dca796c30043d4208a1040c59cb610ba09fd0f6e5ecb610ba09290f6e8241413fa6bd0a996c300417621e570b6b8715c172e08d704338265c2eae0ad70b2b8555c2b2e0a833226824443c22464d0fcb9c0b4d85a2c01351690034184e1d5b0aad878ecd0596a2d860082ec4158e1ec7046d82b6c2a761cdb34165b0b618020bb1055387a9c11b60adb0fad874ecd05b08410f48873c2e05b48cd38069d1343ab61e8304218710c3cf60c0723e6872cc52d547cd860082ec43d26400d0f618731c158e16c70f63829f417fa175b046d8536c15b61ed714b58276c3df61d270a9d829ec11f61cdb04598554c148a1cf10a8c8210413321fc90b74877a42bd20bd9042b8ce142ff20ba10f2a8204c16ae14f90a2b9bf542a8a1d630e4d87accb19b159b11c089c6a919b0c0105d882174184e0a270f138756c2eb614db0aad87b6c3c76147b05c38531c294e097b0f038210439e2151916008fa041802099324a685694114a0a4504a992364113a2e6aa4a6c2ec410ba0999194887b7412aa0a0d05c482a2413120a6504f482e828c9b0c0105d88590ce89a0c270ead8556c3c761d7b0420873c43d2215a9196a5d136398609fd191e59136e71a16a50ed28b004881a14a70e5382a9c3d4e16430ead85d6c11b60adb1f71879ec16f61f5b0e9d82e649c1a32910bac5ce368b1a700d200682b0c3ab60ac70b21879ec11b6296b053d9e2c28b1b0c01042e8264c184e0a270ead85d6c2ab61e3b0a3d875ec3a0e0b870a638529c3b4e173b04bd8541c2b0e15a7350694434861a16432f8682e6410523291042087b744e96175904fe85294138a2d6b04a9875d413a6336b0a6685452be1b0bb104c982294388a0a450bac873c412a615a90ed492364113a1d3330dc82832861b0c01042e8264c2a32415511248566412a608290e218227410821edd04aa82832a21b0c0127068546482aa15990f488fd929c1b0c0105d8826442b2208410e78820a4d8a96a0d860082a942b4a1d9905cc85464105232910b218988a981b1d5b0bad8289ce019640d8abe9bf52881b2c0125fa85a9c2a3214db0b3d5c036298e14a716009003610ba0ac30f6187af43db94ff584b4977543eb21d2505928789429b208d739fa52fd63b4a282ab9fac765c14ae1f570a6b8300413261fff128d8565c2eae1e570b6b8715c3f4e1e9704338265c15ae16570aab8735c3f2e0a830b218fb8cb36a0ac306138289c2c4e1e270ead85d6c11b614db0aad878ec28f61d7b0e8382e1c294e1da70b9d825ec2a0e15870ad3877ec3c0e6b75045282a94138a5a3504a9824442fda336b258482e64ca6a09d2b5bac3004176241750ad288e0c173245750ac88264439e20841040485f0453c94575842e85d645c7a15bd14d58e9acd9627659042b505d618020bb1042e8264cf8ea1c450522873c412a61591044e85d6491b20a0d0e998268428fa61b8be3ac300414ca57b50bac854a4b0ea1e1104208f64c5c79587585cc918d4119214573bda87b5c2a0a08573b2c89074d96208e8bbdac5df4f26957b5860082ec410ba09930ac88264439e208411cf582444173217c10f6e825d496120bf504a9874cc17c61ce30582566d610020c0105d8821742d4a1da50fd28719458020ab30a538729c154e1ea70f6b8756c2eb608db056d85df416761e7b04c38309c16f61efb0fad87dec3a761cc33a9a85d642b2209910e788210412220c4105cc82324145217c10ee087b7417b21d751c15878f4137a1f6d0eab87de4777614570e4d9a4d43d6608e90b598a552ea6b085d0ade8b8f2ca6b14cd0be085452f26b69350474564d628fa0a0cb49ac7a4c39161e8b0f5987ecc2b361e9b0e898544c3cc615630a298788c4a754635842e821a43db95a3585d88264c3d8a09c50e78878ec3a761d5b056d8309c3d4e74359a7282b0aa86b1e930579857cc3d6614730acd8266c3a2615130f318558c28a61e231ee15bf563f3a1e930e898544c164615230f318558c6c9d6bd58fce877cc2fe61eb305d98726c3dd66dd4aeeac71248ba9) (ReplayFast.packedGroup 6 0x1c7cb0f1c55f4fc46225b057585bac3dd615eb0f59856cc1766147305798272c12d61f6b05b585fcc1736087304d8856c4c9c65b150f925538e3b523b14b271c7a4c3b0a15850a29827b4838948e3842e87a4c13264fa330a88309c144e16270f138756c2eb608db0a6d878ec28f61d7b0fc38531c294e1da7052385eec2e8e1e070f6e8254c3c7a15d30e249418c10ae54633f1182bac2dd61eeb0af587acc2b660bb30a3982bcc13961f6b05b585fcc1736087304d8856c428a65b150ec287c9411b21f970ed48271476295463b831883c4d5460b570e999bc8c38c61512b831de68c176150638fce9d9646dda7e232fd1c537416461d12a7d1c2ec414fa09fd33969f794298e1cc7056385b1c2ba61d5b0bad8236c29b60c070e238751c174e153b0a2392a8cf34709450b6285714138a14570e7887e5c15e208d90ed887124a86a09b104188dfc42ce21f2515bc877cad54762a305d852a8e176247230e9998a8e113a0b1d0e7885a3416ae39850e4e871242cda6f230a898744c12c616231ee18748c16461d57042b8274439996f2384cd9648c28e615f2ab91c78c4a86a09b0a391c20043b621c630a898726c13361eb30a3985acc3be615f315109148c28ae15b13d40826c28a4717e305ab9648ea10233beb491c2acc17fa0892b891c2c8ca2471453053185372824716d73c115f88e3f3a157d0b3e853729c470b3115e05d88e2d36622305d98512472617a238aa29bf54d7aa169b151082ecc726162238ed88726c2d361eb305d9877cc3b962a2113605908e7b1a6fd4a211c5f041251782385d88264c9a3a751d29f69aaf438ae1fa70f4b8235c2eae0ad70b2b8555c2b2e17973ff694bf4a706094504529f10ce1861e7137618210c388655c31abf8254aab8717ed16408531c3ab60c2704d387b0c14fa0bfd0f6b822cc38920c05302e5bb0e180209930e4e8fb8ce89a4bdd33968309c15821d5b0420851ec3af61ffb05c38231c138e0aa1048c87564141a6b1d0a99852745c7a1fe30e3e5c30e18020bb12da19d13497ba0c2705608756c10821e3b05c382a847ad61cf0ada1c217410861edd060082ec4298e1cc705638756c2eb608db0bed82aec180e090706138269c13b6153b055387b0c5cda1cf10ef48ce14f48609c1061485f0410ae1685395e5e90e180208410a88824a417422fcb0afa8545412e97c4385d88264c95fa14c705638fb8c3ab608db0b218710c3b7609a70a9d82a9c3f2e09530ff4823642aa61c49053e82ff43dae08b30602981743eda17ed1a7a8c23aa707099339819ea0c95fa14c705638fb8c3ab608db0b218710c3b760c0704d3854ec154e1f9704a987fa411b215530b22829f417fa0a650f6b822ccb4b97a8386008264cf4063ee33a2692f74ce5a0c2705138789c15821d5b0bad8536c10820b8704e38529c2d7615070ad38781c15423985050695c0c12a60a330e3e8b8f2ae070bb10b22829943fe209290eba8cfc42a297303860082ec4132657fd3d019d13497ba0c2705138789c15821d5b0bad8536c10821e3b05c38529c2d761e070550873c4141a089d05448254c14ca144504945e80e10ba1643042187e5c11b21edd0a6382b1c3ab608db055d8301c184e09a70a9d82a9c3d862e6d053e82ff43bd215530f6b822ccb4ba0a65054285114cd7a0856abfec300417620993257e8531c398e0ac71f718756c2eb608db0b2185f6c3b760c0706138269c1176153b055387e5c2fd21fe91736873c411b20a7d05fe8554c3dae08b32d2e82994b6da1ed30420854442942727ca57ed0034ce5a3fcaa97ec54a4d77a1e830b218210c38860c0105d88264c38ae1fa70f4b8235c2eae0ad70b2b8555c2b2e17970fcb823648f7a4fbd0a638731c158e16c70ead85d6c11b614db0bed82cec3b7614fb06038309c134e08bb0add8201c2a760aa7047d986f45cda0a7d05fe8554c3dae08b32d2e949f414ca16450f69873c4f4fa1e812b6e5e9f6180208410a8882684e4fb3aeb0aba549f618020bb104a282294a8fa1cf10ee29e5745401547d8f0482b1428ae17d90f34857e4104248d50f598726c3a266fd50b11852e410ad4fbda00699cb42c4e2c5130de51ef610ba16e9131e87b0ad77b3ee33a2699cb4144e16270bad8236c38ae1fa70f4b8235c2eae0ad70b2b8555c2b2e17970b5d85eecdd7a61bd8600828643942769d04205baf615d22aff042b85a14cd7b0c010494827042f8272bcb55ec261c981a1586b95ec2ec410ba09930eba95cf4c1aa296b223c8fb8c97ba09fd12d09d74428fa1da90ead878ec3ff60b870a538283412a66b1d044e8e61439e1573d85d88217413264b090f69920f4d47a4bdd042187b74298e1cc7056385b1c3ab6175b046d8536c38921dbb060387bec2a7608fb05fc8ba8414ca1cf105ec8dbb414fa0bfd0a4485de43dae145704599bf52d47b0bb1042e85ba43d860c270f138756c29b61e3b05c38531c3c0e1cf10f6e829941086147d1655520f61762085d04a29af742dd21ec306138756c3c760b870a63873c43dba0b890421964d2d7bb7ddd25eecfb8ce89a672d0b138b14418317ddd85d8821742c8608430fcb87b7411b214c705638756c11b61dbb0a9d8ba8439e20bfd056287b5c28ae08b30bfc98c72adbb0c0105d89da7414fa0bfd04fe99cb43dae2e3d223c8531c398e0ac70b63822cc2c8615530ead85d6c11b614db0fcb82cec3b760c0704c38711c3a8e09a7045d856ec2a761447046c96974a2ba094504529e57439e21e0905628515c3cd215f90bf4871242d8214c1184787db453c9795d8600858442fda160905e08a792a2bb5b6d0532879a4288a4b9d042b878542ff21d570b918744c389236ecad2ec2ec43f1215a50602981743eda17ed0af6873c43aae1e091ead8bf544336308f1ee1856743e8a1d1d19df8258c2a25605d84e98588c3a261c9b04cd8dbb43d661473042b85acc3be615f319f890a42973b0c0105d88264c393a0a650b2287b4c39a614450e78875d42cea08570f60877d42ff217890b98871242d1a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x149b0bf98762c173617ab04398567412267d8b2ac55f4ae3b62782b0432826943db209570bcb919cc176617f30a7582e6c38b67d8b0b76823b447e216710eab9cb2c61be0b57215885eb415d63ef10f5985c1c3e0e0af33e74856c43ab6175b0620825443c761fdb0b9d82c4475e9782b84ab9a32c1882502b23658755aa05708010f4987ffc11da382f2158879f43afa0aeb0b7587bac2bd6253b0f59856cc1766147305858272c3f561f6b0e4d8216c2c960b6b0a8d85fcc3b160b9b04398567412267d8b0b4082f4c2c320b2905c182da438b22f7b0ee69caca8d971e8d334582d5ce5961d193e255cb2e3b621e9337a585e5a85971e3b0a9d874ec3ab608db056d8309c158e1ea718565e32e3eb6253517b05a32e3b621e9326a58755ccd160b573e2587464de97467305d985fcc29d60b9b0e2d9f62c15da16ed11f88514c2ce21663186f8244c856221ed0e4d5352e10020c0104768e0bc85620aeb0f75827ac2bd61eb305d987ecc28e61fab0fb58726c10b60b9b0bd5821cc12267d8b2af985e5c2d02638b126f5492e435a308d2125d0ac43a257c4b8fff9bc8c3a2609132158879f42cc60aeb0b7587bac2bd61eb30ad982ecc28e60af30fb582dcc2c960b6b0a8d85fcc3b1608730ad8826c4a1020b830b0c96c54e361638b8fad894d472597d8b8f499602c9be6159d2e858244aab17161905e9957cc17061681298482ca429c60b690ee68bdea83171c6123455fa2e180209351cd8821545001768b86008ab041761668b8bd68b5128d1708010fce87a4cda1642b10e898726c1536169b0f4d886b43d6615b305d987ecc2d661df304858562c14961e4b0ed5829ac1236159b0b8582d2c28b614eb0f4585a042c420a210610878842ed2540b35f98567429ba700b26f99742e6a36230eb685c20043d261fff057585bac3dd615eb184687acc2b660bb30a3987dac3936085b0a858592c2a3617f30ec582e6c10e61d13048985a043cfa1d69051083084a816159d2c0582f4c2c320b830e2c5502e3b620a9d0b7688fc4baa9580b8f49856749be633a0b805c7e742c3217c91b249a55456020bc50b9e87764c4461539245982b44b7e7148d0f165afce3f3a1fff0a2e82b242c32364934aa87d1417056df38a86902229be71d850b818234aabe708ed0ef2859342b3a1dcd0e465a7ce10021c9b0f4d87acc3f6616b30f45873a429d209c92d985dbce10021f9d0f4985ca4165214dd057587bac2bd61eb305d9851cc3e561d1b0e4d82cac10e61d130e9a85a042d921f410ea08268c15da1d530eda583ce28c23f2aa079c7a4c3ffe178b04d5825ac3ed6161b0e4d946cc3a1a1d130a8982f4c2f3a0b5304f68bcfc3e0614c92e245b5ce3f3a1e9305758566ca24565738f4985acc3b661eb305d98272c12d61f6b0e4d82e6c3a2615130f118748c28a65b6905e9856728ce71eeb21588a8fab4e749b30fce9d1cc649e71a9115d873a429ba14c93639c2bac3d662c3aba39d0ac43cfa0aeb0b7587bac2bd6225b0f59856cc176614730579825ac3ed60b6b0bf982e6c10e615b104d89938cb62a7fb0b5d9c7ffc389249b334d990ac415d61eeb0f5982ecc15e609ab0fb5946cc2fe61d0d1cf085e72d36772551e9f526ce3afa263b2a8a546ce3ffe09ab0fb58b7b2fd670c010fbc823e413420a68bb59c73c413421788b359cc66c2be546b3a9968795cba655ab38ed8856c45baa61c8b959c76c42e121d1cb159c76c43d26145305a9965542b394cb38f498726c2d3662230f5982ecc2b3614eb3d99522ce3d261c9b0b4d9d88cc4461eb305d987d142e8a1d6b0acd853ac3a3a7b33b9698514ab6671c431d3a5accede4657230e8990ccc2a2563338459920ca8667096325195f4ce80a20992ae99c219cda6761d305cb534ce3e4a33f904e58772c8a671eb305d9877cc3de62ceca499c59f4c3c571338560858a2a2671f9d0f498517414c61453179f8566c17361f9b0f5982ecc28e60af30ed98ff5294671f9d0f498f70c3fba1e230a298566c3b361eb30ad982bcc2c56149b04d887b54105a14e2a419c7a4ca0c636ed0b3e8544c3a267dd305318548c28a6159b05cd87acc17660af30ed98b3b297a70bb1045282b1413a617ed0e785f74e3f3a1e930ef985fcc3fe61eb305d9851cc39361eeb0fcd8544c3a2651d38a919c48ac3a7099720695074ec2a20c2705138589c3ab6175b046d8591c298e14a70e7d85d1c3e4e7cd2b969c7bb42b3952d38a4194952c5a7225b0abe8f56af9a7085d04c999644c9a609533c6987b72c9a714450ed1872e2f1a71c9d0e719a48c17461c6d0b2a82c74115940d3842e8264c824609030b6b8715c3f4e1e97046b85d5c15ae16570aab8565c2f2e7fed0a418a5acb0a60b330459820942c4a1525059285c944d221ed719fc8566c3f360bfd234887acc28e66151057987fcc184e16270ead8236c10760b870fc38591c298e14a70ed385d1c3e4e1edd04a98738cd2466193167682e8c10ad5853842e8264cfa261ed7055982ff48d22615106138289c2c4e1d5b0bad8236c1076177b0b7d82e1c3f0e16470a638529c3b4e15270ba387c9c3dba09530f1e8738cd24616230e249864c1746085705fc9aa4ac3270c010e4e82a3438da20f10b2a82c747fd615c504e2822b42d421d90b549c7e7417b208573ac285a14ecb21e8d26e48537416ae15c920498e7e4ae2614570baa82d543c62163d04d8899a417d5409384a285b14138a14570fcb82364c63957139cfc874cc28ae081d0f18826c415e61eb30ed5829ac291a0a2cbe89c304c180a48e30b52852cc16862c013ef28529c394e16a70f1e8756c2eb614db0edd82dec2b8e167b0e249418c10ae54e30fcb82364c3c63dc31ead93f8c39360a9b0b4d8266c3d6615b305d9851cc2d661df30eb5855ac3b9614eb0af9826c42b625b150f92876142b0a230f1f7653f8e10021f9d0f498544c3a261c630f1187f74f3c614530acd8766c3d6615b30579858ac145609b10f6a82c84105a0b94bcf1c598c3cc60b570a2b859542f52) (ReplayFast.packedGroup 6 0x5b879c3287aa2d70f080127fd8d6e467f241870f5982bcc3a9609cb364387c942ea226910b408766c3e5215b305b4897d4299608392a585061e100208cb0acd89a449a661f250ae58772c2b660bb305a587bccd90e17510a5885a043e520b69041c851e2d90f08010558828c42d0216c905b485ee43c715887840087e743be60bf30bf987acc2b660bb305798722c3a9614cb0ed98252cda0e3d951bcd8a46c167a153d0b6485a0414620ab1041c859e2da0f1f9d0e74853a48b421ec92dfd5141e3b621e930aa2874a457724ffb0a7487a14130a1c8b0f59877cc2b160a4b04658566c2ce216190a29820c428b21dd30f3c5481e3dba1f9d0f1e87b8c108616551bcd871f417ba2570b203c912447814407b1fd95feaf00f16430aac5601e132614451a40917eae00f16e30fbc5401e18020ac10a6082e62fff7097b0bad85c9c47814ffb9adc8cfe48b4157fb84a999fee15c65b32a3fdc8d8410b97bfb8af19facab7f708730454851cc2bd614dca9fdc5b04108163fb8af68568c536d7dfb85d8857142d8a2514a6fdc2ec4114a2d14aafdc85942ba21ecca2fdc2ec413260a6504228511457d971fb8aad895843ab626090faf5fbee10ba38e5060c5bbee1526087d0f6e5dbee4d2256fb8f4985e74545a0b9cbd7dc7e9c10021f0d0e2b8235c2eae0ad70b2b8565c12ae1dad0430829842d0216b30ed987acc17661f6b0bf982e6cedb550fb85c78798416dd40fb86009d5ec3ab614c71d3c85c9c114e175b0a6d8291c104e1fbb050c8be84108216830ee08585443815d7b9ba08b424dcf614c2babdc2c9cfcf615a30b49515ee180214c112ce565ee29760c071388525ee184e607b0b13545ee2a6a16153f45505ee3eae5e7abf3dc7f1c2d055e7b852b9be02dcf7085d1a2087b74114e17bd0a6d87eec18315a7b8ed69a9ee3f3a150d36f99b024164a6cb116de9a42429ba1ce514a55d1ee1296174b13bc591ee3fb21f573ddd5e1eed2124cb10bce82e743d6633cca83dc76b4f6b1607b8ead8236c298e1f2711e05beee10021f9d36588d1d439d234c70a745eeeecdb6256104cb906ecb37609690efc8715c3f4e1e97046b85d5c15ae0957128d871243b5a463aacddc2e5c13b26f80a4ddcb12492e251bb8fb5914cc29d541bb8e2482fe4e6760ad70fd39eaec172e086704ec96582f57709690e2b8235c4a3642bb0f4b85d5c8c7542bb855685d5c10ce179705ab9a96c18021ca5056c90924577214570af182a4c164e08a70ead8536c137614c7190e82f6c290e20090e508e47416c214550b0a828d2e67717a1317087d6413b242493e6d8715c3f4e1e9705cb8235c2eae0ad70b2b8565c2d0a463b1d248cfe444120aad0aa28531c16ae14570ead8578c74c1463b8ed894f6c2f426fdb317090924f9b616570acb85a1429923a4919fc85acc3b6617b30aa285d143d660bb30fd98752c2fe6154b0b38877643aa21e38b7edc798412ad4fdb8412858944d2233f90acd87e6c3d66147305799cf6e3fe62ceca9edc565c10021f9d352d90924f9b616570b4285324543a7659120e9c68416d21ce90a6e82ca42bba57310bcc8c1e467f217510b405db6e2c1a42092a0459b6e3db268b0a36dc300410ba0b650bb2874bc146a0ba30a438e0242d257cdb8f6c85e5ab9b7088d0aab5b36e10ba09930fe18288c3d5e60db0b499796c3f0a17270b1485d6c2d7560db842e8264c3f861eaf1ef58a0242d25775b842e8264c140617df05378230c2bc6162734e482a4aa6b76df32264824342c1a7954aeadc5d142c3a455b105585672aab71d150bad8541a8ab708010b0e8567411d615b30435875343bca168104989f352bcb70ba30b498a0241571765b8400856c45c3a09b0a32dc76c415e609cb1d2e5a96ea7222d0919405c96e297a1594a92dc5e74173a0aed1a185f16e3b624d9b057985bcc3de61eb30ad982ecc12161dab0acd85c2c10d6145b0ee59ae6c6996164d04a691b242bca1de50468859c4453659950be45ae6e3b621e93050e8587428a61671166882d443e6a1d4ca6cdc76c42b6209b105a88fb828b370b85166882ad417e1699b860082174a496160d0a8687834831672ab355582ecc2fe6084b0b658772c1656176b0a7582e6c38b61d352b55829f485621e7d0ebe82bac2dd609eb0af5894ec3d6615b30fd9851cc2ee60af30e4d828ac2936154b04398244c38c6791b05b285d943eca161f048f876c42b6209b10be896c543e4a1ef10b38942042a3e17ad0b968f3ac1469791b8ecb87d5c14ae08010600876c417621fff3f7585e043dc209e10af08745c2e2e1c9704c08579c3fce0a7f1676856c4136215d90bb382544b62a1f25054287bc42ce265152840820c41212579905a085504102e09950fdf82bb416d217bf0bd685e542f0a15290f3f859fc38fe1d1904bf85ffc2afe0bff0ebf877fc16fe15ff0fbf827fc29fe1eff0b7f82bfc39fe147f047f85dfc4cde1f39043f5fbae18020bb12fb5829442ca21e51059b852dc10021db11676856c413621fd72d8a87c943de21671328a9420410620b41055b830dc16d217ad0bca85cb4140a15290aa3853e415b615faafb5c76c43d2651610b6b8535c12ae1d573e959a1ac10ca1ca504d282e943db2179739659f62c16ae0aed0b76872d4296a14530b388fc043cc61e09042b8515cfcd60c4134745f9ae18027a6b0ead8556c2df608410f988728439f17a6b85d885f6c16760b11363587d6c11b6153b0e788274475e96c6b8600821043e621ca10ad8873e412a23d4b0f7d5a1ae18021db13c658b3b42b6209b1314082544b62a1f25054287bc42ce265152840820c41882579905ab8538c10820aed0bca8574c11421ca10bc28746410ba6eab0e5382a9c2d4e175b046d8536c2f0e0ac70f4382cd46d896eab84c98254c2f46266eab55c744cd3e671a90e749dbcc29d16aab8f7585a6c849572ab840087a4c3ffe08ed2b4a90ac43cfa1d7d057585bac3dd609eb0af5894ec3d6615b305d987ecc28e60b0b04e587eac3ed61c9b042d8592c2a36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df30acd9082411d614eb0e75856cc17661473060587e2c1636145b0f7982f2c136264770fcb823645292290f04188515ceba24316b23bc590c7eea14c2bc3bc2bcc3ed615b10bce825443eda1ecd177a82452ff6f1e930fec85a14a3760bd90bce82e74a4b63c6119e687f4c3d664d33057982364136248610fcb85f4428ae1cc50af1823e2cb6f150d04ab516dee352289ebcdbc20043b620af30e458746c393615b104d8912dc3cfa42b10ebe85bac2bd676590ad9851cc291608732d8a87c948cb61d850b3899454134608310fe882d0416d2699b0f54512de3f3a1ce90e89820f42c722c3ab85bc76c43f3a1e930ac982bb43b0a3ad10ace87c9429ba1f0921eb51cde3d660bb30ef98566c29d64208b99bc20043d262c490fb5823ac29d61eb30ad982ecc39e61df3061585aac2b361f730fe5822ac16361ef31676856c4958e61d71b4a828042fc2174118658ab2c176a0aed0a299665c14c61dd30eca873d2f86f2c492e1bc7dac11d614eb348487acc2b660bb30acd87e2c1636145b37eb8517416060bdd1c889cf5c15316fd78fce853743d46153d049e96f5c15da4df2adebc7a4c28a61e1d138d5cf5e112a17e10b4058f5e55ba14dca1ebc258c3a397dd78e7282c0c13696dd785918548cdae575d78acd853acadf565d785769e75a8baf1e1d04195e75e2e06152304695a75e100216811b4a9475e14421eb0b0ebc2c0c2e066d732ccb57b5e100216b70b078747cace20b9f0fb58298410c23378b56bdfd5c38ae1e970fd385d5c85af16573e6bc20042b2e08d7056b8255c2aae0a6104309e35e2d0258d78b59876cc3d660bb30fb585fcc17364208bfabc715cecae4e5733ab92d5caeaf0c050f6b59d5e3b6e1c770f3b85cdca4ae1d36a5abcaed4f2ae1ed710258235cf52e0956aeabca5143b756d578fb5853ac3d660bb30ef987bccc50179578e4d85a6c13361eb305d9851cc3be614eb0af999e5c73c25796a72bc747cc32d7657848b9195aacaf283d19508530a8caf1db1053887c5c152e09e70ef39495e1166322cb12bc59147ae142578e5385a9c2eb614db05bd859ec68c954578400876c43916168b0f4587acc17661fb30ef9853ac13e6567133cb95e5c2b6217911cf055e5e576a0b9cb3cbcaed42f3947978563963647df15b9784c98531c158e16c70ead8236c29b614fb0a9d82a9c11f6759784a985e8c9bf5659784c885644ed1579978bd185a0ab32f1f9d0a898244c409615dd04d15865e2d6e160f051f854fc2e7e567105cf8a7b43cbd669799a5830028d2f778730135ea5e645a1556ad4bc5aa42cb16a97842e8264c3b7617bb0ead8236c3af614c704e38589c3dba3d010a2199d1c29861c830f7a8254c17c61c7ca84bdfc5c8cce4617378b5fc5e62f214ad378bc5d5c862d4f17857987bcc3d660bb30acd853acedf55b178a368e6544a2262e10446903ecbaf543178fd38595c2b2e1e97046b82b5cdc2e14a705538c5e45afe1d5b046d87eb412ae0b27056382d5ca78e4e16b70bd199cc42d4e17842b9071cef0e0bf930135185e295a169304538536c3f760c191cca9951ac42f085d220b830643b761fbb0ead8536c298e08a721e35105e732a48170ead8715c9dcd4817860082ec410ba09930aad878ec2ef616fb0a638271c3dba09e3349185c9c114e175b0a6d87f6c2e7615a70fdd87fa41582084105508528438fa39630a7c87e0c114a0aa5056282f642e72095331fd873c43f920bed1cb853b9e1802085d0f498264c15761dbb04838711c184e0b2704d387fa41126169305608718c13c616e30af1852b43dba09530e6382b1c2d8e1ec70aa985d6c11b614db056d87bec2a7608fb0a238736c2d1a08410a5093e9ca5a60915273385b343eda0ad30a6187a0c2cae1fa70acb8255c16ae1e97046b85d5c15ae41c70bce9de1c3ed660270f5985f14b1994e6785d885ce413a22f2b0bbc5199e1802099305d18568c12a616e30b628c8743ab615db0edd830643fd23995056085d841802085d05508528439f21efb04fd85d6c29b61cc705e38b6145b014fa785d882f64125217790e4182914158a6ba794328274a974f0801060087e7410ba1e9304c99ac9c2f420a61043085a042d661db3043987acc176614730fb5877ac2fe60b9b0af589a44edb650a120bd975242a1a08d50e6a8c2b4144e16270bad8236c2d7615870bdd87c9c18320a1912e89b74411921edd0494878f410fa17c104e085374d24616230ad187d342c7a095304818574c3aea14530e818533ab64f162718565ac9e10ba41c73b139de1cc04e774739e382e8c28ae3cb92f135d49e18021dbb05dd87eec3ab6175b0a6d8556c39f608a704208224c2ba23e14af13de89ca04e37a5060c5d89e2c1a150d048694cb4da657a27bbc39dd1cc04e73c705d18515c1802085d281382c9c114e1d5b0a6d8556c138e1fbb0ff482b0410821edd05508846aa04f43c7042e5809e10022abd1899826c42b624ac70b18877cc2d021eb30ba087dac15aa1fcd05ce5cf1e17f20856a9e3c2174174643c799848224afb8f1f9d060e85c54173a1f6b0a7587acc17661dab0535878ac7222148d24e4854f413a941c78412858942a4a0b2513488cfe42b361f9b0f59851cc15e66ac78ff992b1e13627f870ad854b1e100217330412858942a4a0b2513488cfe42b361d9b0f59856cc15e61f6b0a859574478c20c31172487ac43e226f478b2085a029e8f154519fc5dd1e13f21e3104d859d1ed68e1643042e8e3942eb16b4784c9827142c862ce4a9a3c590c1802085d0a6188b543dba08410ed482b043fd165478ed68255a8a8f2f050b4982a4c3dc60ae311e083004132614c70e6382b1c2d8e53910ead85d6c11b614db0edd8309c3c8e0aa70a23828641832095305468b80429a609a110108530aa88f0be113d25911e2a061f2304695e11e12c620acac23d6da413461e12a423c5e643c317047841e99752a08f1fe10ac282fc2808f17dd37e45fe1e10021db128408dafc2ce17787857987bcccf0f1eb305d9877ccb691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4adf85fc827e4395e2491053750b7e14ae16d70a6b9bd7ad9bf1f5904ec85d5ca9bf16570acb8235c38ae44c905cb5a37e14ae40dea46fc22cc180a595f31779dd7a81bf1d9737af5fd7e13261fad10605bd7e2eae4f5f8fab9c57aeebf1f9d0f498301490663d2abdafc20043f3a695f22af8575413aa0bb30a4a872543b661eeb2cb85357e2f3a0b9d0a76873b4c5a9455f8bf9853acfa91595f86029f97ad2bf162b33c3878aae2bf165728afc265cdcbd615f8ed98c804be917e5f84598d9acfc456e5f8e2b9297a9cbf08010fce8575413aa1ee50b7285a04152a14dca52fdd17c16660ab32bab8235c6cd61597242f9817a98bf08d131b75d17ed33e1597046b9c17caeae2bb51b359217efc461ed6b82fd817c17f27f9eb02fc7b5cc6667f9f8fce87a4c576a1ed706028565c11ae7957155e8744ce5de1513129987a343de609f305d987ecc29d6092b0bce82e742baa0b5305e987f745e7d699f86099eebc3cae419f04339c93a833f09930e4e82ff43a0a08d7043392bbc2e6a1597397782fe413f208570a2b9447c2d8a531f238f85ea4ae3e09530a538729c3ab6175b0edd8751c164e1efb0ff483064d2460a930f9c830a438da14f90f9899a5aae3f1da30a419cc7a8e3f09933ef28d5fc12a61da3398fd547c1125531f84c98278cfbca357f04a98768c8a3e7def2a8fc2c9cb23e1726a28fc751c168e591f8ead85d6c3c7615a725e95447e10ba7c1f0a538729c154e1d5b0bad8236c3b760b270f7d87d6c158e2491198482174d24663ef1e5c87fa2f83f0c0104c9872748bde1d5b0edd8751c164e7def349182a4c3b461c6d04a996fbc2f521fe9060c830a4c7de669704fd82a8429b60bc7243756fbe10ba1edd0e6385d6c174e67fab1f7c7ce415d21f78bef7c264c393a16e30af18254c38da1da30b49517be2df614c72a0482174393a379133d78589c11b617470f939ad8438da15e3044987b743c7a17a91cfc87ce4a9594aefa1779cbbe3aae15973177d0dbcc1dd42ef8fce854942aae1d570acb85394d812333b34848ac8415aa506f0fb5523be3b621df317408dfe2c1df2fd5191a856c45642179d0fa885134db91576fb89983002cedf09930a6382b1c3ab608db061382a9c71021ec2b1b7c56c486df0af30f7987acc1766159b0a7589a446c95656fb0b78bc6a8adf1df30ff987acc28e61f6b0fcd89a441739616f8ed882bcc2de61eb30ad9877cc3b56086b0b38872348d917a6f85d8876242d1208aca537c76c411a215b1057985bcc3d6615b30ef9876ac10d616710e468e60288df179d155e946eab0df0bf904fc878ba90df40310f719a48aa0df1eb30e9e876ac29ba09dd0aee8da34eb9217151a6559ebe3b7625510bdd5eebe3d1a08673a279c93c12d21d05046b8565c3cae085d3b67912bc2a4a0bf904fc8215c28ae0ba3284b82ea42f5209a92d579aa3c2e6a76af3ee39303c16ad76afaa049e08c809e7de50b718224ab55f1f850fe49d49c143266970ae887ae429f60afb0ead8236c28f6157b0a8c915ea895f6a2f245782d5c838e4696a457c27343f5a36c114658b824e3f67ffb11e082c9c2e4e1f2704538bc143ab6175b046d8536c28f61d7b0bbd8591c294e1da70e7d8291c2b4e16070fdd94d1c2a32662f0aab9635cbe9e269127ed8566c10ae1eb305d187e1415e62ceb30e7598bea79e085727ed8aaf4b29d6a2fade785ccc3e6608250b129071c9fb6478f05ab8215c3f5a28cb170488f04e3f60b270b9387c9c114e1d5b0bad8236c29b6177b0b238529c3b4e1cfb0ad38581c3f7653ceade7d1a5c951e0b570b8693722a79f0c0105d88264c17466dd129698254c15c66ecf30e78574413a208410e7882a8429421f1d0f965873e3d721cb9157f90c5c2fb16ecf8ad282294b00d76cf859287894557a08d7234b82d5c3f5a36c11465905ece3f67ffb11e082c9c2e4e08a70ead85d6c29b6147b0ebd8591c294e1cfb05238569c3f765f4f0b8692a3abe9f2f0529a385464b29e155721a7853aca3760bb3042b87bcc17461f850fe495552869f09930bce9496c3eda3c610ae98254c2b461c8305228274ab29f0c01042e82a0c29862d8535278215ca376179d05ce87db4103a2ef5042082a8429423c410f965a93e3f0a1fc904cc5c93e172e1ff93f1482c942b2e784f046b8d9acd961744f853e82ff4172e15973c27c7fe4909e08d722645213e29b2251b0fcb8850c6715404f859387c9cbf1f1d5b046d8529c2c4e7d32abc7c5c9c60121eb8a3c7c5e5c2b2e15570fce87a4c11ae145319fc9071cd812159b0ecd85e6c3f361eb30ad987ecc28e617730579858ac3e561f6b265882dac2e561ff304d882dd43a6a77f7040085a04d1d21fd12d645aa3e15ae4a8fbb7b85be43c4a17c506128295c991d5c8f8530821842d014c8f860082174ea1e164905a485d242cce09d70b7b857dc121e170f05fb82ddc2fee0bf904fc87fe4e5ee150d047b875dcd81258d705d182ff4fc1e1fe93a0787eec697214db04539a48aea1f71f72afb8255c3d2e0bf904fc87fe4132e1fa70bab8795c10ce6e0ebf07c2004f86e1f9cb707c2e5c17fa16570e2b8555c2b2e08d70bcb8515cd81258d7218b85ea4d81e0b5721fb9d03ad81f085d2607ca32c3db9740f8fce88134549a69090fb5823ac29d61eb30ad982ecc3a561dab0455874d4291a5bf73bfbc5f8415ca7dd7056a9efde3a7a14dcadfbc20043f3a168120e4872542a7a3910a1fbc20043f3a7dc7162482b3c181e5c36aafbc583412ae150d04868787c17ce4ff536995c7de3d2e09573f7b854342aad7ef7a77b8715c3f4e42d6a77bc305cbdad76f78f4b85d5c11ae1fa70aab8715ca5ee0957397bc543485ad52f78acb90bdac5ef1cd905b450bde10021f9d327b8799412ca0a1f0a86904a2c9ef179704ab85434d4f6469736048aaf4f0f60a7d0ecb8219c14ae09970f2b82e5c16ae7fed0fd68a32c92f623c114b082c9c2e4e08a70ead85d6c29b61d7b0bbd85bec2a0e0a470fdd9fedc10ae0ba336e89e1dc3d66) (ReplayFast.packedGroup 6 0x1f0d051a60f0615e609f30af98e3ac3d661fb30a3982bac3d16099b2158ad903ab831f5b046d82a9c58025160e2e0c7f8cb3a985c184c9854cc2c661f2cece0d3fd42a9e46b2f4e0c78ec2a761d3b0ead8236c15b60c2705638acebc38308010fce820942c4a26911adc8cfe42b360b9b0bcd87acc17661fb30585858ac3dd67e9537dd9b2c439d214e929ca87a7515821f4104e49de242da98ac1840087e742d0217c90b90830f42da9a2c184c98590c138a7434fe60f5904de468b4105758744c3d661c8b6da063306a00e0840fa60d99942ce1b4c18a5382a9c3ab608db061382b1c8ff666a0fc60c2ab4958db8c1a158a2d03b1830c2705138756c2eb6147b0b5d8546479f21d990f08878a3c1831db10e4d8266c3d6614730b59877cc2be6fb4104d86bd062d0a2a1d0a64934cc29ba0b690ea2876e4b10e15dd2ce4859c3f68308313b2d859c3b6831f9d0e74853a4107a6c7352c062d063f3a1e931b769d9642a261d1305918548c29ba1cbd0531891b428a59d418fce8758cee8e1e31048982bcc16461eb30a6e876ac14d61d3d0a468a983f2831f9d0b9182344122615b10ab18758c15e616f3112d87acc2b661ddd0ed5821ac6996154cff20c76c43d261df30f258566c2ce21dd979408514bec831cd92d396d9074b0214e8eb20c7e743d266f230e898544c12c616630a6e8788c28a6159b05cd87e6c3d660bb30a3982bcc3b666ac6f120c7e7417ba5731242382da3f8831db13c988587415e616f30f59856cc3be60c0b0b3882d44a08d94418fd68767bc883160d422087554bdbd84418f868255bf0836d5717ea946ec2b6273370482825442f2e1f850fe4ade047e220a190edd82eec3ab6175b0bbd8529db7021cfb1600822e42fb209a9354b6de0610021f5b0e6d8df2c11b60adb048182a9c3d8ed380edc0c20042ab614c70a538fc44dba22dcb0481b4e066d2a15411dd278e06b9b60956d1c0c2bac3dd683818f5982ecc3ed617f305cd913c3db031f9d36049635cd212179d05ce8cf343d66162b2f04696063f3a1d1338238544bf3031f9d0af2857742c99998197568eeebd30308010ed887e743d261fff0a298598c12261d230a7e85a54127a092d0e7a89c6c124209090fa2852439d031fa9175063a0618020993223c8a5ac12a63feb13a282cd43f6a0a830b1a822843b2209c52d998c77c2fc6343ef940c548cb391b2818bd68a4c3a50314fd0e8964a06121a4ff4f140c30c4a102161d05798d6841459bc818ed887e743d2617b105a8873b4cade15b10ace82bcc2de61ef30e8e87f4c3d6615b305d98564c3b560b1b0ee58d3443e4ac7010f4287f742d4590818fce87a4c2d661db3043987acc176614730e4d82e6c2bd642b10e898544c3a460923289165c063a4614dcf380c2d44a4b1a7018e8e856738e030b510e76856c4cd921e4ced80c565c2caeeb018f6b822cda4026ac10e2b8235c3d2e0ad70bcb90924172ebd011d24ab0037a0316b304d9876cc10e61eb30ad982ecc28e609cb0fb58726c10b60b6b0bf982e6c2bd642b10e898544c2c46b1010b9a995cc16ea40f2d880c76c417621e9304c98555cb1ae1e0d1f789c2dc2e0e1f070a298756c2eb615d310bf878ec298e14a70b5d873ec148e09530b428561456e20ad3042b859c4abf61e090b14885b439e1d2018bd08715d0401e201860a85e54fa7e0a34c100c235c3d2e0ad70bcb90924172eac01a33982ecc2fe61dcb0bb5853ac1736c40105ba9aecb88031e930b9a90824d3361e0d3cdb87acc2d660aeb2158916dc3c4614533a2c87d1461bda00186008210412524f2cbfffc300413261f8528038210438aa36a50a5282714eb2d5bff84ec874149b914bff85d2997fc16c153ffa4ff83002c7ff1f970bcb8235c28ae2bb9042b537fe7a7616c3052199dbacbff15db299f82f6af3ff3ed511e082e8caf1d49ff849a854d438aa3350b0ffdfdfca1fe1795347f83054142a5aff3d7f92dfc135a14b6bd7fc26b43fcd5aff860082174c2a2687116a28309c2c4e1d050ead8236c298e09c70eed87b74108622410e5082d82d1ff453f051a82e94ef6150ff9ad89edfc155a0816bfbfced144212170704439dec43ab608db0e529d4faf6ff4b7f249f87414b97d4b7f8fac87294134a0ba504ec82b643db25bbf0e24915fcb27e553f3f1f515fe877e14c705638756c11b60b2704d382a9c1526169333df931fcfc7e27d51f788d9942bc617a118aa8a59438ae627f04d68737ac4ff09ad0be78733c10de2bb90f97531fe132626b122ef98fec174617a104a98c5542dc62965203f8715cff7d407f855682f7aff7f0aad052782b3c3f9e146f15dc822bacf7f306505569177c2bbd5bbf8aad8736c4a221d5b056d89c84fc7d43bf860082174441271bf060a828542faa7e3f042087b74394208430f7188d52e37f3755042e546fe295a5cbf1da2506fe18020bb1042e8285417a208410f6e8210c38fa09a10f508303410ea1fb50bda8274c2c1248d90e78572fe180277b130a88309c2c4e1d5b046d8531c138e1ddb3f9f85604170235b105b08f742fe7f7e513b9f9f8fc9e7f0c151faa5dcfe1802085d0bca828d4142a2be10f6e8728410862240a99fc756c29b614c715785f4fe2e0e08870ead8236cea7f14c71178554fe2e0e29451658514fe2f2a0a352c9fc5c1c528a26f0a49fd8544ef623b4534388c3fcfc7f09ad055687d7adc7f4561259891742ec7f1f950606558fe3ab608db0a638589c64115a3f8edd97e3c2f754a3f85a7876fc100a204ab11fc2174182a36910f1a570fe28da417ab61fc7b0c448a1574ba1fd6ec4a87f67df3bd898544184e0a270b13944c43ab6175b046d8531c2d7617bb050c93f7e5d220929050a878d2cfbf3ecb06138589c3ab608db0a6385eec56d553df8b8699132c7bf4e5f3c6482bac2d0253f10f598722c2f961f6b3c045177e132614c70e6382b1c3ab6175b046d8269c174e0aa7220357b7ecdbe5160b76fc286455fe0c18bb6fc77cc2b3644f0b36fdb37c85be1ef70f8785a3c81bd))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x888f2a8c7e7415d67bf74ac861546120a5131335087b0c6ac214c70b638bcb43ab614db0edd853ec3f8e64a13f3d823ecb5c279970a2285f643c6a08cd0e5c6b9463f3a1e935e28b69442cc609630a298566c17361eb305d98726c3dd65fa2ed28c544d34a31c9b054d87a6c13361eb30ad987ecc28e61dab0605825cc2be6148d55c89772378a308010fce87a4da0a21df305f985fcc3fe61eb30ad982ecc28e6167305798202c1456166b05d587e6d5722148d0a2998b542cc6dd9106167414610021db10fce87a4da72214530acd8766c17361eb30ad982ecc2ce60af30405828ac2cd60bab0a46aae442ce262d5061895b24145a153d0f1085653572308010ea887ac46fda0a2104b074e4610021f9d0b31828753b221eb30615a5645bb231e2170c86764610021db105798202d4b2216411bf68cd0c3d6195918ed5852344f01a5918400876c42ce60af304e587dac393609610ace8244c144216ed0f58859c414722b94f0c8c74f42b29a1919b0d8715c2cae15970bab8235c172eee918fd387a5c18021f9d0f498264c10ce1ed71a7882b5c2aaead110bd0afe847492160d0b59876cc10e61eb305d9851cc39161d1b0e4d8216c173615eb21588744c2a261c6363b08215da622eb1105ab85eb42f2a2d4519808531c398e0ac70f638756c2eb608db056d85f6c3cf6170704d387bec2f0e1e47053d85a1c154e1cdb0b1a82cd42c2a85e104208714c2aa6144504d18514c107a1e630bb48515c2a520a050f98873e42e5a174d6d107ac463f3a1e930b318258c28a61e230a6e74c463f3a1e9305128946c29b21f970b21a644416ae166304b18b0535a23c5e175b0858343c1a085743088946c29b21f970b21a644416ae8e117b0890ac3322317ad0bcab9b848596e1a13c658b5145f0a0c270513884944e6a1d5b0bad8720c3af6177b0a63825ec39f67ffec708f5905ec230aeb0f75857ac3d660bb30a3982bcdcbc186118400a0f04136215b166f082d5c2f5a17955208829f466021cc7056385d6c11b617870b4382a9c166a85e10aa9a40443d6616b30ef9875ad40220a010e909ba5429d1a4118600b8684f1962d45594085854424a08410aa98208577c2a0110b5987acd20231c8b0e4d912db402308010ed893a542d021eb30aa882d043be616710e74854241516168b1adc856cc17660acb0a7585e143a3230deddf0d0ac43cfa0aeb0b7587bac2bd61eb30ad982ecc28e61ccb04e587dac3a361c9b05b58526c2fe608732ccb8718cd0d5cde1fe6090ac43dd615eb05d9851cdcbc317f30439be3038bc334f16cf0617861326095314b589d13b3c3366b2a2b9e55c10ce1ed7056b8555dd6c242b12925a1e8410ae1f0d6b20b6d0416ae251b0a6c85eb43f0a1f970b21b9b8505c214a50552a5383cdc333010f7e8531c398e0ac71f228fb8c43fa1d5b0bad8236c2b221c830b83830ec2f0e0ba70b4382a9d1d0182e1b3508b515c3420c2710fe828d43ab616150ebd8f64c5021b4e1857991cdc3de594e1d470827442ba25a3532cb829947c8a1e0719808fbf46e01a8e18bab8d3c410021ed705cbbed843f421c610fd387a5c15ae16810b59876cc10e61eb305d9851cc39360b9b0af590ac43a26151355b0b1d863f3a51d30f497ed863d2e1fa7056baad85d6c376595c606ad8610aedfa1053e8cc04298e1cc7056385b1dfb421d5b0bad8236c29b608c9055d853ec180e17070e238309c134e17870a9d85a1c154e08fb0a2382994166a34f1040082ec43d2609937830858343dae0b97713087e8438c21fa70f4b82b5c2d0216b30ed987acc17661c9b05cd8744c2a2616230e31872e4fbf617d904a9826e412f2157905628554c39e2145305f69895c2cc655fb0e418b3bbc4c31e970fd38300417620ad77230b618415822811045083034101a1e4314b582e242f466ba6f230c5e5417aa168d05ab82b34de464554ec30c58d5e242161505ab858a500c2fcc0f830c2e5d7f421f0d0fd39515c39d2251b4030c536545821f96dfd0eee841001dfa18600821759b421f0d042a87e54f19608410b0ab86842a6a0ac17ed087b730f43080145d0aee863f421c610fd387a5c15ae78d70aab62e863d2e1fa71b359e55c947e1ed72158b59042f2a0b56fed0c531c158e16c70ead8236c29b6db20e6d0f06843e1a6ac1049a87b0c2e0e1f070ead85d6c2ab61f870a638529c2d761cfb05238209dc642168d1e809e65c49e20accf0d0c5c1c528a3650e0d0c300410ba17a17650884243d2e9aa10b06b32846ca20a350b0a87b7450220843045085b0c184e1d5b054382e1c64899aa18fd39e55c557a4a3f0f86b3284c52208db0fad8c4c4103a579722b7853ac17660b574e50c7bcdf181eca18f86ac285994309930a6382b1c2d8e1d5b046d8536c157614fb06038309c154e08fb053285b0c3d868b2104998d394aeddb0a1ff908301c3c0e1d5b0a6d8529c3c4e30acff90c300410ba6291046d87dec15f608870ee3828d42c2a1edd140887284424a08430bd196a5438f9bb219372828d3b64314fb060382a9c11f60a654590c264c3d7208b90bd18b86c2fb1e32184c99ab04126a16c30f6185c1c3e0e088713728756c2eb608db0a638529c2d761cfb05238209c2c0e3d0117e882994f32e09330f5c8254c15a655fb0b147c4865a5a099316a28cc04298e1cc705638756c2eb608db0bed879ec180e170704d385e1c14f616870553829942c6a0c150b0a82cd5b442093313a276886132609532dcb85e8c2a32232f1c62889247ae21d10c910c5a95ab82d0217e10708863ffe0c050adf7f08770425160de10c21742bfa1edcce10c7a4c2f3a2ba105ce730863e868c218aa182d0c3dfa2e3cea10cb004294e0aa70ead8236c3b760ac736e86e086580214a705538756c11b6170705638cc043e1a3750e810c300410ba516116008529c394e0aa70b538756c2eb608db0a6d853ec2e0e1efb0bc38791c3ef60ac70f438cc0587820c150b0a820d4166a1edd0420852841142c5c10bec872e4169a172d0ede830338783) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa08984988222381131e950f9060226298e14a735b06fc26104a26911adc8566c1736179b160e873a43d660bb30fd98de6c2f161d4b04a582e2c632a5d610eec66c261326155b0fad8756c11b60c2705538b393a61314d11bf664c2615aea308f184c2e95c341a309e158bb424a2c1830991e08ef94febdbd0996bc8264bba131d550ed694d6bda1381f10a3287294174a0ad90f6cb14242c1a84410ed69b37b8a130c01042eba7c43aaaedf15f04a182416ca17650f4f8233c179e9f7115dc852b4155a0baf051aa0ac42a3dbe098ed8829f43bfa162f0ae78f4fc8a0e16850a648a8fc6b720bb30ba285fcde9818609842e8264d2412c4090b0185afc2d9e082f15dcac7c4295a0aad3bad6482610ba09930fe18208c14461cdd05df8273c145e089315dcac7c4164e1e6f05568756c107e09bb0b7d9efeb8813b8091a78ac7c42b9db809cc04ac7c4f9b59809860082ec4295a0aad6004823c429e209810ec09ebfd1fe20816e004c919418020bb15bf885dc43ee2158105c082add1fe3553f25ff8fbc36fe30c0105d88264cc8f61c850ee787d3c39de2bb90ed78578c15260b2704538756c29b6155b04dd85bec298e14873dfd87de4441214550e5094fec1469edf18600821742e921f4904c782ddc2eee1dfd15dcac7c429ee14ad05568d2e43ef235f505497a7c63caef1f105fb941ec16edf1f1c8f88255b63e3241d38d0b4bc323e31dad2d3d9b37c121a4a14c0f8c295d3de1fef1842e8531c138e5206cf78c535d6de1eef1860085e55650239251f787dbc7ade2085edb78c5b5d4de1d6f18ed6969ed81e244c8d378c7d5d8de3faf14378c2acc3dadfaf1f578a6bc43bfa1ed6cd78f2bc412adeaf18f6b8765dc1e1caf18ed6969ec81bee441494074bc63f3a16850a648b0749a66ecf10e74a2dc46f35dcf18476bfdc488ddecf18ed89ae1cb10e1d450b3887545e1e20b690e4582a2c2d161e8b0f59856cc17661fb30f2582d2c3b9609f3162a7c3c63b721fb90f1c881541561e0f184338265d7ee1c0f18b06a4a0301e31e85312c7fdc79b621e92dfb8c795d96e1df718f06926eb3ee316850a6487e74ecb2241d38d08a8749a6623430e7485775c482158b0ec587acc17660af30ed992184e8f5cb71cc38bcdc316e315dd6cb87cdc616eae6714358b8685ad621d555eb8852b592e22464deb8dd964483a71a16558aa5c51362edb10a67a39c42cbe16850a64826e445361ca32699873a5b2e3747b712082ecc3b15a9718a36b25c682f6517b0a5287814c7fe0c010b218be14184e1d5b04dd875ec507a2d3b19f285b0455d61668c738c76c43f3a1faf0a67abd04da0de6718b9a85c35c342d6b130a887554a37e0c273b2c89074e3421d5b0a3d875ec298e09196138851b49e7dc2718fffb31c411a215b10f7990dbc176615ab0e86731c63f3a1ccf0b4285324583a62f72699853742a5209452b989e01c2f3217cecc38c2ec410ba0993435898e2d6d621d5505babc6c5fb62e9c1137282a0c7d960c2705138756c2eb61d7b0a638529c3b4e16bb04bdb0ec5d76208a505228711412a61cf10e21986143db9ebb1860082175b1820b990b21824443c225a3504208f64c3db9c3b18600aeac410b9fdb1f4d8aa6c59562155776d8c7a4c3aaecdb184688866c5faa08ed0ad88567415e61eb30ef99f16c294614531aa6828757901e9b1c4d8aa6c6295a2aa53f1f626c6726a1556f8d8c51b4cdb61ea54f58830044dca0a831358830546ed65455466067ac7c34266a128bd8589c11b61f277f986dac616ead6b184ab876b4b4f651950ed69b97b0d63e4410ed6a110375631edd0f1487e54142a0ac10f1a72ac62b360b9b0fcd87acc176614730579876cce7b5c2b185d6bad83056315e30a438e0241525dcb1860087c35c34278cb334585e556502417b0b0a852942a0a1e0504208228439422aa5128d98ffc84ae164319da9595b11631fa70acb82d5c155a778710269635c3ed635657c607fcc61802085d3350ad304184e1d5b054382e1c298e0b35275087b743f2a0a3506068585411422810dd98c2e8c2a0a1692cd98c20043b621e930bc887e44396e0ab1055682bcc789a1ef2d198c540c11a5c331bd7d9f98306631d051cca96c5c5e0a6406ce98e864412d217fd0b2b8565c38aeb531846b85d5d2a6357577298c2b5c3d2e1fa75c98614c6122615dd0a896e4c7886234f1043387b5c2aae1f0d70d094fb47e22668b42a882d5c10ae8e1137919d9653a8214570b02b50c558621f970bcb823642d0a4d330ba287d1447e2fe410f5982bcc3ed6085b0ad885674cbae1d51316a628c63c1a497151c08b124f2aeb4e10fb5823ac3d6615b30acd87dcc3f9608ab7c206b0c6cd420c270b138756c11b631f8ea18cbe141352162716288ba83886317a15c1899a2c4211b831843387b5c2aaef6d136049635c435ab4e14be899a2c16ad90318fce87a4d8ec21d130a9e8537413baafd10a2982bb44429afd18f4985f4c3cc625550eec8ad9412c197d1840087e743d26204d22af87dac11d60bb30f59856cc3ce608f3041582eac3cd6171b0e958566c181608ab0a2d8523583a2f9d10a898244cbb9259970aee8754c2dda14dd34eb9e11c148209410e9a876d3f3a308010fce87a4c2cc6096375888514c29ba1d1305768540c3bba0bb505209a75b83a31f9d0f49aae44bb92166304b18514c29ba0aed04c28eb43eda31f9d0f49858343c1ae1a129f699a2c16ae8551042babd443ac6166304b1a33443d660aeb0acd9b75c29ba14530a81826145bea145b0e2d856cc17660a9b3a3d82f743a258cd18fff859cc15e6080b0fb587fac3936085b55c8aa34415da152304c28eb45a501a8d1840087a4d5ca21453316a87f143b36159d0ad98f1842a160c31044487ac41842164104b06bd463b621f9d0fffb694534a2091305918548d78a21fc572a887acc2ce60af3040587dac3fd6ab910a7e98b54127a1d3d0aceb75442ce23c6105f9820cc2b66095aeea8c20041862092d0f58879ac2c820bb304b08742c1842) (ReplayFast.packedGroup 6 0x8010acb85a0411ae1c5763346aba63d2e1fa727af62ba6182e16b70a9fa4ba3a5d31757617464ba6bdae68def174d49c54cd24e5ee174e23a42c1a09ad04ab85434121a1f5746746b3a63d42080ce674c79849fe98ce9cc74825a43a0a0a574a74d1acca72217a112d0a39a43ab608db6c74c529cb64d98e9d47487984172da8e9a7fa85e3db38188e9856b826b5c6d21e9779b4afda428ce17b7059bb9da5a4d1bf698fd3a5da43f3a1e930bae8214c13de1f9f04a787984d33d9769ecb4b9da6a1f6c6696db48287c109e1df71d2476da610020a610430879842aee1f8f0b407cda63a0acd690bd087e9db2d1e36984008285c3d6e1e0f057782c7c3c7e179f216fb19a4b91dcd69ccb48235c3f4e1c57633482005b2d209570530821842cae15970b40765a6d1be0956ccb4c20043b6217910a28851c4146e1db70e9ba85a53cd21736d0b4c23b429ca7a290f2689a4450421faacf34c5c34b47e53912027ad9a31cd317bb0f93ad9a65d426efb042e659a628a60b853223699a6c1e60800e334c76cce812615efd34d157c870a7b5eed34c514cc88e14dcf534c556c514228e54d848756c39c63a60e934c76b4bdbd92698eaaad1a43e1a5160e134e71a48c621dbb0fdd8756d88d19c698aad87d6c3ab608db059382a9cd6c1b469f23487b5ba8d32c4918c08c2e3c8d32eb97c349458388d338094044611a6aa7e3d90fc34c300410ba0ab369d482d242e921f490f7b8543c3e1e168f0ebb827643a0a1fe905dd85eec3f76175b046d8536c39f608270b138229c3d865a3f04c985fdc2d0616d30a6985a4c297214ad0436851b411ee0a0f040782fe4838eeea8e9d4c795c10ba099353548280c2c061e030e8b87edc2a9e08c304ec87414184e0a270b138756c2eb608db0aad82e1c2d7615870bdd8221c7e222ea1050cb3aa42abed1a9256fb06a3a3530c01049a854d4b5c24422e0d4c52b410da146d54c485f7c15beeea9ae988bf555911cea986008a3458d521dd5050a821043d420c0cd354c5b5db551c6a9849a854d4b5c20a15049476aa7895216f905fc827e43eae099704338f144172ef4a90a97876bdb9523f110aad8756cb2f5dca9a850892442f7608db0e5d8581c4e21f4a9bc658fc4410ae145728988bcb46ac1c4a9ff948785c2b6e1e4f04ec87415115209ad191abc2a311535c3f0a6f7c2a65faae0a90436beca43bbde0a9a2f08fc45f65288290eef7fca6132e9e29052bbf8a410ce3c514b9482e5dee531d053170917847e2197298436851b43aae2fd505abbeca610021db10fce87a4c3ffe5d3126af938c4f262ac89057985bcc3de61eb30ad982ecc3be6090b053582bac2b360beb0ee5856ac3a1a0c1d0ace853b439da14530b38830c4ee2a6f690f92895543eea17750b4089c6c145a0b630ac68263429ba1dc91b6585c646535fe298a56826b4155ada28cf14c20942c4a269119fc8566c3f361eb30a3982bcc3fe6f8c14514852b4135a0a576d14c219c16ae0b970eab8276506618a29d4c4ac224646a0ba504ec8713c2f1e0967052789584aa7eb648ee14c25a414aecc2943789458398531ed7641485be42a0a84296e8487ffc28bec9c90597610a63aaa1fff4c14aa0a4155d98298b42a2b252611a829e4e48215b90531f575814620a6b27e3ef0f814c5e1c1019b02984cbb1625f9925161042e8264df792b1c905018580c3ff2dd0904d6b2725ede20adf0e57877f576621f27046d8589c3e1a08c2fde4c30041762085d04c982b742dba1fc304118308c392e14930ffcb7424135a0aad64e482c9c2e4e0a5f0f6f820fc3d5e1d5b0bad877f42ab61e3b0b238291dd39215d104e88210439e21c55059885cb3d3930acd0b0a9b36b93931fd90b42a2b25da11b1c9f9648765c3b5a095704d682ab43cae1d572a9f8219c16ae8309059385c9c3ab6175b0f1d85dec2df614c70b5d873ec3e1a417b1d04991ec394a09a5042b82e8d94918ac98a64afc23e5931dfd32a36cb2610ba3ed511e087b74164e1ee304218bd93f9931ff96e84b3924104a1625134893f6c646a41c71adc8cfe42b361d9b05cd85e6c3f361eb30ad982ecc3f6614730bb982bcc2f161f6b274a8532c12961eeb05c587fcc2b6209b1053e8576412a217d174448535dd692974904abaed24a2c1974986008217416921f49047b9796c101dbb49eaa4b4e2506920b56f5a4c217413261fc304118288cc1b61e6f0e4982294164e3b65047c60d2761121ca504d28755c28ae08573cff8578c119241490a9498bdbaa93085d0b06822348522145731408555c3cae16d705abaecc42bc63ed505938756c2c8e1edd0fce878f428aa379b0f9682b2413ba081d054c826742fc268e8e724ec7c410ce14d76e246d92610ba830905938756c150e0b870a6387b7428aa0a35060a82cd41086eef0e524c2ec410ba1edd2bb79e7fc42da14b90ae8873c42fb228110b98b1703b8931fff0e6b85b5dc88209570efeb8e25a7121d9706008217410ae1d5705d1894457662553f20bd82c9c2e4e09a521248756c2eb60a8705c387e1c298e16bb0e7d8291cc102db8904e685a358f120b356bc485b042faa3ec4ebc4c3004146a0acd042a8a8538f130c01060a8ddac542a0accedc4c2d5d27121e8b0fd9827cc2b6209512bb787ae3a71346db048f64e27fde23d3ef1c4ceb6ddd121dfd042b8795c3b2e0b571f6a88f04164e1f270ead8236c2c4efef11e9f909246e021f96e2c4c52b5d3121ff96e84aa62526129188f4c4c7f652311a989991a9071d631294410acf6c62610da146d0faf646263ff2dd0904ab821b428da1d57191abba2416ad9e898a368755bdd131db10f4987ffc75b664b12e98ab2249abe7931057987bcc3d660bb30ef98242c11161e4b04658566c2b5615d90e86830751912159d0f18873b429da6f690b388514c1612176338986b22611dafc410ace6322610021db1060e8567439da16713b8a830c44aaa48ef0b4087324b70e62f6f444d52c45efe379b0f0c95cc3e113088d2dd86c2262e661f33041285894dc7d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x146b0f59856cc3be6158b0525822ac3c361619505c85a0418420a210b10b7ae43d620b515a5c77ae63c4a17c5042c7bae610021e93060e9acc5f2b252c722b787dac11d61eb30ad98562c2d560a6b048d8566c18161f8b04558786c28b6ecb9505c85a0418421e210510bf0e439ea2389725c8760d2cd1ecb98400ae2e59c72e8b8c65cd357de97315257d9c6d2e62ce2161d725c652e63fc2e700f25cc76c42ce21745346a612e610020a41461c6e2e63c328939589c85a03d17308010ed882365a8d20a410ff085a042ce2174513aa682e610021f9d0f4987ffc14829238ef9cc295c11aecf39579cc2ab416adcf39ac6b8e92478a2099704338755c172e146d619871ce7c7020a577a9c7ece6100217330f99820942c4a26910acd8766c3d6615b30fb58542d7a72169d316a9a75416a251d6de9cc2004133a2bd10618822243d620c2137a37d4e7347285391e2882d5c11ae1cad63348e9230a7308d704d6b19a4e5821d0528508219c132eee38c49cc20041842fc38d89cc20043b620a410b2087905ce021671061887ac43c4a0c250f8c7b8e6a87e1556d71cc74543c69ce398400876c4184208910b40859c41482e700d31cc2004184214910b40ae8e61862da398b2087ac33473f23905d28555c3aae146d42347c8e63aae146d736c8555b2473164104a082ed43a9a17dd1b507f0e610021f9d0f10a8263387309d93a1f7b0e6139a086d052bad0e3187309410f5a7d0e6fca23ecada1ce036412d2d0390fac82e943db2593f0e2b8565c2cae0ad70fd387a5c2f2e08d70babbb9659051d0398acb8595d4db216f90a52854143d2ef1590e2ba5765f7b2161704db8797c111a77b1784494ffc180217955d9085b04b5fdfbd9c9ec858342aae61ff710087ffc3aae08570468856c46bda1ef2c9eced7643f4e9dd905af8257c2cbe172f04d69317b3bb3088d30ff82b5c11ae8dd98eab9317c10adb5d98aab82235c40195d98b9a82b5c2eaeb9d904338265db961b9d98fd38215c3aae08ed046bb5b64135a08d117ea8c8d42b62159d057985bcc3d6615b30ed58302c10d634d104a687934294608b540788d533adb309ad191a911bbcdb377b1135869b66b27eae59043387a5c15ae17570ffc8265d65b1aad98ead85d6c184e1ca718566cb6638ae08d70aab87e9db9b2ee596e58891947269bcd9ee1485e5bb9b30c010b0687834c5c245e10bca914fc2f422c25047285b0410821ca159648215cf776099312328755d9562323517ea823b5b9e24a6f0ace8946c6862b4c11540603662b2edf5904ecb3d63beb31dd705a787e3c2c9ed558e7acc74155cb2fb5953ac8719c3dce16177aac69d662cae8d5905c8b3963f6b31f9d0f498570c178617c30a4b859dc16be833170ac85b7da2b216af05fc823b4135a08d10f67825342d0a1c6b0a9c851cc3e958d598babb9563eab31ce70a8bb1563aab30b8f04a7b1563cab308d70e2bb15663f4ea958c2acc265dee51f9598fd5821ac3d6615b304759db7b52b3a15904cb8219d62b1f1598bd08b51362b3ce5905cb74567d4d23f1122a3785667daac268d0acc7d64174a1ed904ec964fc2b1e9269772cc5e847de1ae5984469a1c39cb31f0d7b946396779326547734cafa642f423c510b6b87a5c14ae1f574d2c82ff4172d9a598600876c417621e93056b82e5c3a0ad3990e28829442ca21e510a338575c2c6e153704db85edc166e14b774cc85434121a1f550b06a53a43e6e1fad2d1f9013c83a60ab7050cb67a43fae08c90b59826cc3b6617b305fc87acc2b660bb30fd982bcc3a96166b0bf982e6c2a9617ab0a46b6e64143a161d0a29859c4170a1d510f58878e43c621dd8edccc30b4145a1c630f18822c411261dd90b11874e3a7331d050fd38219c3aae17577ccc8583482f61fad04ab854342cae08d70acb8715c16ae155730a88309c3ab614c70a5392e9bf33316570fd3ba664172d999985cdb7ba3d3331c570eab8255c11ae42d70acbb67a43b66ca9905d996ffc1736dee905ab6fa6612ae1e97056b87e9c78a21f57052bb49a56d33160d0a86824348d65e699e14c8255c3cc21e97056b87e9da4d1da99b6f99b024164a6cb176c072a662d661db30f5982ecc3ed617f305cd959c4edb5c2998b068255c2a1af618de4cc7a342daeb919053e82ff438ae0ad7644c879b4142e1eb70f0782c7c3c7e179f0f2785ab43cc2cf190a9282c95c381c8998f4b87e9c11aeab19059285d5d7e320956d04cc288439ea092d0b9e88d337e3316ad0b2b82e5c3cc21597678cfe4653632540927fab19a53dd24e5f057587bac3d660bb30fb585fccce919b198a868539533d1ab1985cb826b546320b9f54f4824342c1a150d667468c6612aeed190f6c8595c3cc215976e149f36bda3316570acb8798410026df37c8c9502551d2c6694f749cb25f4d263defc8cc2434a3e1b919d70c87d6413b209570b568715c3d2e0ad70fd385d5c11aebe190b06824342a1acce905cb6f8678cd215970b2bb67a4a9bdae19e974852b43eaee618fb0cc243599d1b619842e876ecac7e17baf30cf686412ada6198edd85eec3ab608db0a6389f43b4338de90b0685434121a0ad70f4b87e9dc4324ff5052b91acbc43317a1046a8715c2eae1657046bbb06412d298e8f60cc2e5c2b2e0c010ed882ec4393a1d0528508295c10ceebe90e28829442ca21e510f9b98544809e162720e98236db3d21fd70ba385acc3b6617b3046882fe438da1eb305d987ecc139a0af30fd585fcc2f5634d10f58879342a9a1ced0b11859c4d24608310af1830dbd7d315572d1fabba4c2a22ea10bcb8309db3d21d5b0a639fbecddbe75d10fcb8215cb0de1457046c85a149e8d8de9e77485c1429ce0a37057b855bc2dde09ef040fb19a573d3d2696cf4d723c100199e9cf749b024f961a9e98b5b8583c3a3e153f2b388593c3ed614eb0f5982ecc2d660aeb0f15b8ba3bdd3269122af67ba62c56204515906bba6a7daac30e774e2ba415aeaae90fd387a5d4dd196e98ed5a0e041755a6e98530821842cae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a4916ea8d56c15e616f30f59856cc3b560aeb04358d3448562a2c50a898744c12466d72c6e2fad84749216b30ed9821cc3d660bb30a398726c173615eb2158b2b13338b1eb30ad9876ac10d6a1c4c4e2c2bac13d61eb30fd987eac2f56a1c59a6882533838b1e930bf987fcc1766147348a29aaad248a1f9b1c5663b163d8e3300fb62c76c43f3a1e9355c8859c5206215130489a33142a4614dd0a29824f4118a45d6e562c544d8ec21d12f962c54353e8a1c492c6bb67a3c58b08057a6268b163a46a144e162c77cc2fe61eb305d98726c3dd6ecc5bf11ab3162a26eb110e89633170a621f9cfa62e43145442b0c4ea62c5ff412ad94c58acd87e6c3d6614730fb587fcc5442204cec62c7e743d2609130e89854f42cc6da68f862fe60429b9b0c5a5a490ac5348990c58bf987fcc176614730f759aaad228a1f9b758867d162a1acf44f7a2c7ffc78a21cd6e7a2f5d145442ed8118469f88bae8b1f9d0ef985fcc3d660bb30b15876cc3dd63e8d3f1198f5bd68b08ed4cc06ad1778426edee5a2d908c2d658b458bbea3513e68b32150a756cd163d5a172304769b024435a09130bce87dac11d61eb30ad98566c28b6c144e6a2fe46486d18d45c840a99a59e31b54584d9876cc10e615b305d9851cc29360b9b0af5b1d843ec599458eec8ad93d28b09c5146f6a51615d615eb0f59851cc10e63a49274a645163dd6b244f0a2d96dd1c89a1458af285933828b1f9d0f49b1d842ac61e630a6e8514c15da09855198639178c8a1fa70f4baa113ac8b1e930e4d8f1342d35a645982685e738c8b09e70e9b9635c7492d26904ab66916435a524b10268544c3ed6282175886c9162d3642b10a89649163f3a1eeb4b809aaab848b9c210a89609162ce61e730f5982eccebad9c459d24be303d88ba66928f86b116182a0b0d5940631162db2b444fa22c5c7439e1b4459ce883063a88b1fff69348517bc88b0bf9655889a45bee18445846882fe42b61b84585598795d108998458b0fb67a4a2bda845ac6ba99a5b53188458a6bac113e08bd269042f6c1171cb21d550efe87d5c2daeec390f4ba7e13ff0b1f9d0b169c96c14599f858fd385d5c38ae15976bc263e163b62167106189a353af0beff9579cb421414ae0ad70f868235c10ce09970b2ba4e142df21ff904fc82fe478a2f4a905cb64e163ffe3adb17ea8c8d416ae5d313c989357c15e616f30f7987acc2b660bb30539875cc3be6090b044582bac2b361e5b0ab98302c2e16086b0a2d856adbd0a3c5105cb8741473da17350476a1814f196081d1f88afde3bd0b08010ed887e743d261fff7e4287434183a159d46fc853b439da17750fba8514c2ce208c522eb82d8dc50208910f8885d8c29ba098d0b4087aa41392329b317b82843f90b08010ed887e743d2608ed0f06ab2250c0a6b9b0b0e828742ce2145305c29911c294654470a6e85a042f9216310a5487a5445361f210a6c82a43a10b0b57056b8235c132e0a575d828741413b2af050433a7a250ab1af058b06b8e0410ce1d575a708e65428da5b173ba38bc1428ae2d7f5e846ec17360a1ff905cb66c16172ed6050b2b9071da60a160d4458b8e03a60ba605060e85874143a08010ed887e743d261fff0eab851b5900a1e050a828515c3c627747057985bcc3de677870f59856cc17660a9d042b85acc14e61d730ef982bac2b360c0b0a2d856ad8de216710a298743429b21d5122cdb4c24152208a30b40853743e52c088eb02c7d643db216575e6c69817140a16574302d071c2b3a1f6b0a7587acc176616b30ef9a7283140be2050f18a7a25900a1e050a2b7881610021f9d04d882bcc3de61eb305d9877cc18561dab05358566c29d626912ea4b101412ca1d650516710163f3a148d0b16828b4297a0b154f44a2015900b417b0eab6201610021505042bb1bc43f8abff90f0685bb42b2a1521346a6ffe63aae1557060aaec83dff317a17d3c8583414ae086704cbb6fe3aff31db10ef98566c2ce2269105a885674588a1eb0edfceafe53d12ba790eab6afe6135acdf90b7c874143c0a15050b2b82d5c10ae08d105cb8e9242d661eb3057987ac43c621456e6fcfd7e416ad8df9e33c876c3ebf30b75046b8595c15aeb8f90476b13e513f23a490b59876cc3d660bb30fb582e6daaf189f984008f144172e78cb577485e5dcdf21eb30fb585674104a1525059289a4552f21d9b0618856cdacf2150b0610a8223cdf308010ed887e743be6090b0e958566c3a6a26910ace823ac29d615b305d98302c11560b1b0f79a52e5bb7216710fcb830c42e8a08893e6a830852af20a410b208250417f25d5b2023876d389f3081d0b0e82875e1f1b8f98fff874342aae09ab0f5985acd387272c0f87cc76c43d26173553bc87acc15e6080b0fd5b8de57ef33c5105cb9e32d5dd234510bcb8531d29721d5b316a8309c2aa69378d3bcc7a4c2d66159b1d248514c78a20b970aa99e32d5dd234510a638756c184e9379bf3d87b0bc6f31ff91d24876cc176617f305cd859c428a60b5105c287ac417e20bcd045a87933aaf326910ace655e610021f6b0a7587acc176616b30eb987bcc2d02ba390e486a5e610021db10412858944d2233f90acd87e6c3d66147305798202c3fe6167105a8b9c043d620a41051085a03ecf31dbb14a299ebbacf308010b3982bcdb4720960e33cc73b466866f68fd3cc595dd4f1ba798f86945edc612553ef53cc2b5d8e7217356f9c826b411dae2790f86b09e3c4f33c51046bafe8384f308d72c6bad38474920b970e828295c132ecfb8e63cc20043b62f4b926af9157c3ed608eb7ddc82ecc3d6615b30f35877cc2b160c0b0fc58516c3c3294b9589c859c42d02161d0618830843c4268d5051685f1455ee1eb105c6937cb9f73086705abbbae4172e50a1577485e5dbb721f97465cbeee610021db10fb5823ac3d6615b30ef9874ac181608ab0e9aa52e5097216710b408587418620c21725c776e65f0ad43128988515cb0de08570f18823443d61d5b98400876c48abe204d05d987dac11d6) (ReplayFast.packedGroup 6 0x1c570400876c42cae8c550440829c4122ec8150ef363157ff2a1d551f888556c3eb61cdb0ead8236c15b60c27055387b1d20aab055060182c3c2c7ef7e50aaf6c1576b2a22011ab0641563ffe088f049f87cfda02a1d5effcad395de08ae5956a2267e563cce1ce70f738585c2a2e959505f36de5614ae0bad0fd39458413b2fd9545caa8e543cda161704db874fd5a2acb95c57482e7b172b1ce70b1b82bbc3fdead1571caf49a416dda395843385b5c132eb594fecac745c3f6e8d950aad8756c184e170d1596636567e22f044facac5ff5e089b595852bb9653ab2b1f6f4acac2eb59029e5958faba3a534b2b0c0562cac75559c29859584c38561c3ab6175b05c38531c17761f071dc86265610861ff4f8cac3004157609870b3a879d4150609c104946065618026edf061496b84398e08410bad87a85e0518e958b2bb5a54175a8d64eb4aef85415aec6950459a35938d2b8d6506098565c11aef294ed4afa4543f4a615106138756c298e623ef94af4a542e6af7e4e94ae5455da2ab5150bd287e94294a1ea5048285815ec2a15577844822344dcaf67974e08515de12a1d5711c88305416ae1e3522af8758c3c620b1505d982eac3cd65bf2f84ac7a35612b0c01042e87274c2a20c2705138589cfca21d5b0bad8236c28f61d7b05c38531c138e14a70ed3858ec2e7616bb04bd8549c2b4e1747053685e5441e21e35050a821043dba08630fd48210c837e08191ec9854b4125215190ffa821d43b31ed158bd0a34535a2b3f11668acd4d5e1118d15ecb488b847e21b5158aabb94552a2b17fd470a7945612aee3814c8a71457d64ad421289896b84baae3560cc8ac9b95d22b78cb2a1f8b005a84214a705538756c11b60abb0edd82b1c143225d127ef6f8563aaade15856b8235d1aca08b37b0a73857cc2ab9e8c70ac2b5dec2b09570acbae7a4180ae6158b59876cc10e61eb305d9851cc3ed61c9b05cd857acfc468a15e1228744be42b3f111a9aad4c3a42b0c01042e8264d708a0b490ba487d243dee150f0f8785a3c29ee08f70ebb8276417fa1fe90edd82eec3ab6175b0b7d8529c39f6a81504a985b14e00da8158a229e753902bf365680a8599c13ae97e4e80ac7ffdefca0b17043bb5d94435a308d2c6bad385eaca204d4a62a6665844289e4fbf2f9f9411c21c674bf2f5d95f7c9e7e5f3b2825a413b29ce572f27ef96435a308d2c6bad385eaca204d4a62a66643ed608eb05d987acc2b661e6b060d875cc3be61d2b0b55855cc1156145b0602b739411da0c053258adb9556c9e5e5e2f287e9d3ac9c5e5eb228c534180a1fa72c6bad384409a94c54ccca27963ed608eb05d987acc2b661e6b060d875cc3be61d2b0b55855cc1156145b6e72823b556caf8c15b72e6b94183ae9810491b63149be60bc505c2b56e54c728f84cd72c20043b621d35663ca12e42d021e21051087ac416a216710408858743d6a1d8d0516773972fa2f8c0ce72c20043b620b910bc887e4428a20a37049b87adc176e0a770580874dc2ffa0c056072872dc3d621ef305d9853ac3e1a78cb0bce8fc4411da668b045b703963d261eb1057987bcc9e2e1eb305d9830ac14d6159b0a75a9915ff09d765f162bd5932ecbe145042779d963f4eeb6504e68301536ca1dd75fd0a6cc336cbe2c505cb7ad963d2e9d64d5b2c23b5d68af3450bce7cd963f4eed650f4b82b5c2eae1c57796270d96ce5a8365b1c5a31143b762145530c675961166f564f6b2c71255acb1d9728b0a3597708a1ed6fab2c304c175a51610ecbb9596132e0bb1513287d6428ca09a505d28535c13b21ed9056c8219c172e08050f2b82d5c2dae0a570fab87e5c3892e14534cdbcb15d78a16230eab85eb43e1a17956d808cc043a8617430a638731c158e1d5b0bad8236c134e17870a9d85a1c154e0b3542f087fd4c4aef444d132c30143892f2c50fab8795d00ca08ed75e282d5c2dae0867052b8535c12ae0b9744d2b53143f4a160504828515c10ae08d159a285c8c2c1a89c50bca9e32dc342e8251f888753411ca1e34c032ede942f420b570b6b8295c29ae09570eaba74c59842668adbd2c295c29ae16d705d8b169410ced5a570a2a371416ae1d57042b87c342f2aee910bd685a943b4a1fa50e32a308458022d45491090b2c394e15d104e885d6c50221cf13616822ec9c45d5a584278713d134a1fa54e987169612d2d4c50433a2695044a1fa504828255dca628dd8c4d2c2e5c10021f9d0f49b5315094a1e0d1624a091569c2308d10d69635c3ed608eb0f2b85b5c12ae1eb30ad9873cc3be61e4b0b558566c3cb60c0b05a58516def8a08577a52823b45baaeb456012874f42a7a093d04898248c28a65bd70f0e8abdc168a1cf56bfc830843a61f4a58eabad4c514622c010bd082a9c7982d420c252c795c2dae08017f1287a3411dae3250b069e32c16ae09571f8885e55d64a08570b9182345138af725422287ac5ae4a0a210b408f59412c1f7258579a67142de5d7258400825043a9a1fab0e35ba0943d6614730f2587d2d3289eb25ea10944c46ac214c70eadadf143b760c29050c78c9610021db10fcead384611a21ad2c6bbad142f3a1f6b04758bf543d6615b30ef98242c3a561dab0455821ac3a6a34d17cc0a12e429ba16810a9e82884184209130f588248c16a216711aa68abdc1111fe25d312a0895b44ab4e10ad88254496ae0b570eab85e542f5ae5310ed2a48834c4bea254112ad384b1ae9a256d12f909416ad9a25f1128b3b3d44b08af059787cbc2f5a17fd0f868b514f1963f10f112df74c14faac254112c5834f1960b570eab8255c7e22668ad612c2d5dc84a6ad70f869e32c7e22668b46ec790962f427cd733458755b084b0c010aad8271c10821fa90e3e7a0963f56086b0a3587acc2b660bb30acd82a6c38b6c1450489700963f3a1e0d7caca5ba4611a21ad4cc08d345e189cfc59a5687a4b1f8b1e69040c7df17ed8ae444dbe2f6f143ab614c70a538b004615a365105139556c3c69dbc5848385c1d5c71ebc58476a4205838a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabb0edd85c1c184e0aa7060c82865b7ea0c0105d882854108209296740a28343d8615751600875c42a218a0d85d88264d032a0b6d3ef2b50843c6616c2e106f30343ab60abb0edd82865568a0929050abc653981b0c0105d88217413260b877c06828543dba08416406b3a03f01b0bb1042e8264c3cea1edd7806b2037b2ea0b6d61fa7c0361802085d060c8286548ea147d043e827050849fff5842e8261c2b0e1d870ead85d6c11b614c705dd87c1c144e1ebb050caad1412521edd050aaefd757ea1e34edfac78d4b5c2f194f5fac7d5d07e9abf5842e851f4177a2ea10fd285b0ba7eb085d05c38531d47eb1edd61fac7e55132983f5ce7a8219dc5ea0b974bda8265c3aae09577bda9d89c39aab1f574fa82a0ca7be09110f08919343f2e702d3516b0d93d3eb179760fab4bd5b2eaa6d53f7d6c7d6120a1605042b8515d968aa934e0fac27f4ce5a14c70e6382b1c3ab6175b046d85b6c16f6153b053d82ec42f2e0919697a8590cbab209c574a282d648f2e16e90ac88785439e21ed10b0887f03a5eb1f971642a21d3c5eb0b970bfe8755c132ead1562ba6f3d6170eaad90bc3673d612d2f575053e8219de9e98cf5f01ab8f53e9ebd5751980b3084298e1cc705638756c2eb608db0f3d8269c3c8e0ba705538265c180209930eabb15d42f420c350feab71d51b8a0b57042b94b4c12a615d353ba85e5c15061f851f719401c610a14a1140869dd63b621f9d0e6c926cc8ce683c154a28c93c5e7e0bb30ad8826c429ba1d850bf98772c2fa222bb0f928c2150b821e8b0a8487ecc2ce21e9b04f88d4fbeaeb26e54abab55d7e4ea0956cabaf71d43aaeac4505ab715d6182ae9750bfe89b95b529d9758edd88515ecf1e97585cba3595a2ea26e511c8b71d416add175853e8cc04298e1d5b0b83a51d51baa0b56df3aef1d42aadde7585cbb39d42aaeae75f9b28255b9ceb1d550bfe9e32c3aae95310fd2872cc580214a705538756c11b61dbb061382b1c4ba27e7b2c8e629d62c1aa594f93ae3ed599d2c594e93ac27e417f2d214f13ac243515aaec44e13ac5cd5902a150d4bb26f1d73acadc75c862a51d485620aeb0af587acc28e60af30439a711328ebc4751d24a384348eb21a1042e711d62d661db3043987acc176614730e4d82e6c2bd6acc4c43ae16d414ae1d970fffbbed43e3e149f0e4fa9654121ab69976daaeed5b3d1efb5843387ffdaf6a1cd6c7dac24354b29f7b58bd09d89d2ea9d7b58a6bb9ed32f6b975579ea79ed63eaede150486bb6d5526abbb58f4985acc3b6608730f5982ecc28e6178b04e5825ac3a361c9b0bf982e6c2bd6a4353f118744c16a65846f6dac5a14c666d9e90e6aaf0d467f27a23245987d142a26b5450e89616d63d26c2b50acd8766c17361eb30ad982ecc1396162b0fb58746c393614cb051582dac29361db304a587bac2f3a159d3f11824342a261d1305e9b38d410021db10fce874742e8a1d090f92876142d0a09a30aec851743fba14e30a3c872a4172a1681053087b53856b813552ca824353e6a1db10f4982f142b0a1d850b428514c838a7e231847854742b3a1f6b0475853ac3d6615b305d985acc11160a4b058d87bcc2d36d9e92ccb826c43cc61dd3053187f4412125a96ef9ac7354ec4d9f35a459a3cd467f21f45449a63cd63f3a1e936cf4924cc2a261d137c9a8514c3c463dc30a5e872f42e7acd350aceb0cd43a3a62b3395985d14136216593d5082bcb866b1d6b05b587acc2b6617cb0b1582fccaf32331ce69ac200411d614eb0ad982ecc3f961ef30f15856c4ac32331cfc9ac7a4c3e8a0bd30f928e0542b39a935d2cab67a4ec4d89358b59826cc67f21eb30ad985d143ed60b6b5380604d7786ac2c5631a82f143e8ab235060ebd8d39c6bd9e92499a3843ec6bd6356cf49accbac6b7e230b3e92d2439aa61e2e31ac7a4dc46a15850ec28514cc5aa16630acea50d429d6321546626c8d62b3a4cb3411a87dabc46b1f253b118272d046b1eb30575bb313786b1f9d0b59821cc3d6614730e4d857acfc4665731f9f8544b286b1f9d336a87a4b486b1db10fce995cc13ba0bdd466297124b6d216710ec285d1467f1f0358fce87ffc29ba22550a7e780d63b621f9d0f4985acc13661db30439a42043d6615b305d9851cc13961f6b0e8d8726c16d60b9b0af590ac4cae61d130a8985375d622c76105319caa41345f3d584338535c180a099751ea78f574cd2cd44d1eafb7543db20b7577a285e5d15aa3a497b207b75713aae595053ead7531bab17950bd6858d36baba59505cb8255d15aa82d51d248cc043aae8e110a638305416ae1d5b0bd688d1313ab0c01042ea5b542cca0b650bb2824dc13ee1d6f0b8f87c7dddaac8150f0f7bb562e1ab6d50f1a85c1d4eaa0886db6ac587dcc2a9844cb6ac219c132eead4d36ac531c158e1d5b046d8309c154e2c0130a87ab5614aecad4d56aed6542f1dcad58fabb735315ab16b30ed9821cc3d660bb30a3987dac39368f54c16ae4205838a436f6c6a77357e9aa17570b2b8565c3d2ea59504ab7d3563aaa94d50babb5d5329ab16570bab87a5d11aa1d5721b79857d31a9d8d59d248b75331ab159705cb9cb05838a2dd4c46aebd54172e159771c08555c4dca239105ab9de1d333290c505d9876cce582f8c0d7aac5cd42b2ec814c7aac2e6c2bd642b1450a75d563d2e8e94cbaac5e8536a9e755e7e2a5c034eab1d5b046d8529c2c4e2c010b869f4cb36ab1e930fffa0d54138617930fc987c5c292e16770e5f87afc13b2b594c1aac7ffd42aa0be905d6a355411ce1def0bfeb8e531aab1fff5caa826fc162e17170a3b822fda88a3f111800af08372ab17fd54aa82385a4d215e6d4aac7e9de2aad269059b7c557a2aad269052f74557c2aa163f65ca78557eb2ab594d0aac7ffd6f2a9f95792ab39542c6e1def0ff78276544a9ce55f32a8575c2a6e09b70bdba56543e6de65585d68595dde8ac2550a5f87ffc112e1c8f0e9f826fc2ebe9f457bf27c9562e0a0af70ab785bbc13ded594d12ac2eb584ab) (ReplayFast.packedGroup 6 0x8bad40b6825a57cd9f36de9b6825a502d9d36deab6ab5b413b2836d74b68579b06db952d0f2baf9b43c6e14ef479685dbb5adb952d0f2b8213c12ce178f5136755b772da856d04b385e3d7f5a144ec2b6c276410ce996cdcb6fb5941166f364ccb6c295d7cd9e96d8eaa945843eae09d90433a54b43caebe6d0f1b857bd7e5a14eec0b6f61b43aaaea6cdf36f19b5ccda14d776b28304c1166d66d53d6a29d58799d66d8f9ba56b4133de66df6b2822cd5ce9c66dca968795c3aaa1d570a6b8265dbd59ea6d8fffa54b43cae826d0ea78793c12ce178f0aa7a89b617aebead0e27609b7daca08b36e3a94585daca0c13045987d5d68da173572b26d1b610cee381052ba2eb429aeed650609822cd125af7acec36fb594182608b3613abc1b5bf5a0966f836c765c3ffedfad0ea78213c289e1e4f0bc78553d7f5b8bad48d677eb612aeed650459bc9d43cc2160d246f7deb72a5a1e5704cf87cddfd5a165ed3d6e54b5daca0c1304598795d07eaad2d0b068213c166ed694c5d6fb5943eb209d9060285b5c29ae952d76b28304c11661e5704cbbbd1469e21d576e3aa42b42e6a89ad4f568255b2b5b952d76b28304c11661e570eaa856b5e6ca144f72cabded42c1ade74c4d6fb594116615ad713aa33d3235bed650609822cc2b5a170d44967fab638aebead846bb7ab62eae9ead856b8565c3f4e1e9776b2b7cb43eb2146504d282e9413b21ed9056c830143892165704c9a54b5daca0c1304598d3c4f9b6ef456e3aa371416ae08570bd6a02b5d6020a7d19808531c398e0ac70ead85d6c11b6170704d38791c174e0aa7485685cd4182a52d304a98574d1baa952d76b2822cc2f421fd553ba642b7daca0c130459b95942aad80ad8b06822353659bf2d846bb7cb62cae1757056ba3cb35e5bed6504598e0f31e5bdb2d0b9a82235daca0c131a788295ddaca0c130459871258799db2d8f86b2cb3365bed650459b9d95c701cb2d8e24bb4b57a5a952d76b28304c11660b97052b85ff5e42ace74de96fb594116608055f3a7b4b6175aed64d696e54b5daca0c13045985cd4111aebf4ca96c7a34135af92d045985c955ac9f92d8e2b85d5da25a16f9049294585e25a5756c496c5cd5c799f12d860987fe5a4e9d12d8e2487a5c2dae0ad70acbab594182608d75c16858343f4e16576ba6b253414ae1d9728b08535c10ceef450f2ba10b42e6a9d6504e682e5c132e1f570e4eb53155cea9bcd3c658fc45f05a08570b9182345e79a14570b0283064143217a905d49d7445c0214c70ead82aec2e0e1d470536b46a3085ba3cd0aab7e0b6120ac514dc16c595d2f9a1fff0fd3abd55de8ac02d0573878dc3dee1d6f0af7aab5417ddc02d8ecb87ffc39ae540947e6830043f021d1741e682f9b1f9b14d753e6a0f35cf9a144ecbe6c7e9d9299e7cdc3e6b96534f9b1d6f6de68787b0f9b0bb10bb887cddb79b170d71e666f363b7617bb0ead8236c298ed8e8f9e6c758c3c620913335987ac3c79b159751e6c595d879b1e5741e6c3015d7ea1e8d6fa685e85b19ab5cd0eaaa2d156d32a594dae6c255c18020bb14266bc73413c215e16ce6b253412cdd9cd842e85ff54daabcf50f6e8210cec7df1cd860082ec43f3a085d7666871442ca29ccd04b485ff52a9a355b536aa0b3438c6153d0509bc0d417ba1edd042187e55f59aaccd0feb7eb36132609054f268309c144e1d5b0bad8271c39f615270e3e82ba4157208b90e6987e8b059b085d4662bc0d43c7a1edcce66f253417adeccd9f88aa533599b84450468be50415e616f30f59856cc3c960b4b0eec874e3099b1cdb668a82b6d1d89d8cd85d88264c16da176d0f0b856dd7e9a179f74a6821747e220b5b0e6d85d6c15b6ac4cdfa6c75551e99df4ddaa6a1d343c2e15b70bcfa3d376e9a8b450f276dd37cb2ad74dd3a6a2d35b3d2954cd3a6c73542cfa62d2c3a6fcf55e69a096904338255dbe6a76276cf4a2d37869a1f9cf9a6c7e75ea9a090d547487355b3d2c34d8b59876cc10e61eb305d9851cc39360b9b0af5b9d543a25f54de4a68213b6a9bd94d0bfeaa5332a9b355b1ead8544c3a26225b049185c8ca265d94d8433b79355299e94de4a68793b529b0b9764a6e4205838a3a491aad8b75415e61eb305758566c8562cfc51ead8896bbc9b0997732667936398616c30ed28b004294e1d5b0a7d8249c711a1cb8f326c2ec41326924d0bb689b95b2eacd15536aa1135d22a17a50fd2852943d4ae9c1584a649361762085d04c9a313416b61cdb668a85d6c15b60b6d5626c5e1c3d8ea3f4c626c2ec41326a58d0eb689b95b2eaa6d57c26a1136120a4630fc26c300410ba09930e4ebae34150683650fd287a95d382ac8d1f65bd0e43ab60a270b13851ec294e175b046d825ec2e8e0a6d4ac6871d4142a1dd50f6e87664173208410a8c8510c4e9684250bf68f393d71b085d41c687e9458020c190a538756c3dba0abb0a3eb02343c69838dd6468756c294e379105138589cfca2175b046d85aec2e8ec08d4ac6c78d4393a23ead2c6e0c342f4a1fa50a5287a94120a16055b0ca8a34298e1cc705638756c2eb608db051d82cec157617070ea38309c117615bb0a9d82a9c7d961ec30b6187d5c18020bb104c999dbc9bfe1f830f19b4a34142a0a750420824a417a2a001040c85824ed65d28df8ca878d46fd68fc4d146ecc344dcae9c156468756c294e948d11228de43591b0abb06138fb2c7a76c08d5dfa8d5fb291b1c9d0f6d87e1c2c8e14a705468de44144e16273f2885d6c11b616bb0a938569c2e8e0a6d578688dad811b0c01042e828543dba0841049487ea41031af0d860082ec410ba099305419b0fc2cea15c104888775410821cf10f6e8218c16621fa904e982e8412a61de33d376cc361762099305b68ca04184e1d5b69fa60c3617620993508699f7daa1a25d141b2876ec16da1d5b42cab3033aa1b0c0105d88264c298e1cc705638756c2eb608db0edd85e1c154e0c19050c8b00410520b6d04208215559d1a10dfffab0834298e0ac70ead8236c2fb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15c30bc987c5c292e1c770b3b82a3c103e1cbf0ec982e4c2dbe976d0e2f87124180ab96d10258726c1536169b04cd87acc2b660bb30a3985acc3be61d6b044d855ac29d615f36cf4abcb4de465ab37060824342b3a3a1b0e8e6bdb62eaecf6df6b287124180a1e970fd3a9db32edb1e570eaaafab34edb16d70ecb9458413261f5779b68794c3a2e) (ReplayFast.packedGroup 1 0x1daca0bad0acb8595c38ae1fff4d7687afc127e1f3f67b666bb63eae08d70fce87a4d2a5aed650459abdb41386))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114)) (b8 : f 8 = false) (b12 : f 12 = true) (b32 : f 32 = true) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 65, 97, 144, 152, 193, 207, 228] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 97 ||| 2 ^ 144 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 228).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h65, h97, h144, h152, h193, h207, h228]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b48 b72 b76 b96 b103 b114


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xbfe).1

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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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
  (∀ z ∈ ([(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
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

end Packed32Bank.R3


namespace Packed32Bank.R4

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
  (∀ z ∈ ([(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R3.H1 := by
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

end Packed32Bank.R4


namespace Packed32Bank.R5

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
  (∀ z ∈ ([(4,false,true),(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(4,false,false),(48,true,true),(31,true,true),(47,true,true),(35,true,true),(31,false,true),(3,false,true),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R4.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (4 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R5

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 1122313) (.fork (leaf 40134925950983) (leaf 40134925950981))) (.fork (leaf 92919001391241) (.fork (leaf 1138699) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 81605370651179753903570950) (leaf 113811198713999))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 117110136316053) (leaf 118209782161559))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 698225385127853240133640929290) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 52228882915351) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 126945623585573977877397636))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532267569981440010) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661720085) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 132386453901671256282251414) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 140200686117047) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 17248559293) (leaf 17248559289)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 124807791796355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 139035177109791426989342860) (leaf 1695823))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 53331750412361)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579089) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 65427317907527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 142057860575698924233867414) (leaf 1777753))) (.fork (leaf 53332287348809) (.fork (leaf 53332287332425) (leaf 66526963769417)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (leaf 136903762026649) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 53332690051153))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 57731273482279))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805726941411))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775308983))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (.fork (leaf 68727732019293) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358904001) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4243733) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243765))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4211071)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424089) (.fork (leaf 4538777) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4555249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4489723)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13691347020) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 11274616851) (leaf 1597459)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (.fork (leaf 1925139) (leaf 16107044883)) (.fork (leaf 942099) (leaf 1990803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 483363)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 14698250284)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 13087703092) (leaf 14698315828))) (.fork (.fork (leaf 13087719478) (leaf 548923)) (.fork (leaf 1597499) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13691805772) (.fork (leaf 14228676692) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1597555))) (.fork (leaf 16643981379) (.fork (leaf 116561923440716) (leaf 14698512460)))) (.fork (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 14698578004))) (.fork (leaf 131955623329876) (.fork (leaf 876635) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 1794163) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16643981419)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16643981427) (leaf 113))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939949187) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 79790579942186610048679940))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 14844279480323) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552835717))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198828687)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (leaf 97316510998665) (.fork (leaf 114908697043081) (leaf 1204243))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 29139004465157))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136348821) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118208171532423) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 84122774184073))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 10537361555) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 121506840682651) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (leaf 57728185999399) (.fork (leaf 89464347826477860678582308) (leaf 128104447402149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770711055)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943849737030778894))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878))) (.fork (leaf 35737416622125) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466))) (.fork (leaf 1482805) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953443865) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 35738221977629) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211743)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575905) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 54430859288579) (leaf 124808194449539)) (.fork (leaf 1613893) (leaf 117111747322053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 136617030286623793684693124) (leaf 47834058006599))) (.fork (leaf 47833655336967) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 57729796874311) (.fork (leaf 57729796874309) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 57730333810761) (.fork (leaf 57730333745161) (leaf 137826103698209809360273604))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130305886871693))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 132505178595529) (leaf 132505178579145))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045637) (leaf 64327672045589))) (.fork (.fork (leaf 64327135043605) (leaf 134704470319253)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 52232641470535) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631447) (leaf 135804116164759))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 66526963769429))) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 136903761928345)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003676356763) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 1843297) (.fork (leaf 70925010313297) (leaf 53332555735073))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095471648) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 65428391780451) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 110016824881924623630630956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203773452495) (leaf 132507192107241))) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 1990771))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 17114816755) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 2072701))) (.fork (leaf 68727732019261) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243663455) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4292877) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4227349) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4292895) (.fork (leaf 4292907) (leaf 4292909)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4210999) (.fork (leaf 4260159) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4325715) (leaf 4276565)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4292959))) (.fork (leaf 4342113) (.fork (leaf 4309347) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4243835) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))) (.fork (leaf 4538755) (.fork (leaf 4424077) (leaf 4489617)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4473253) (leaf 4506021))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4489647) (leaf 4506031))) (.fork (leaf 4555183) (.fork (leaf 4473267) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 4473271) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4456897) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4456911))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (leaf 4407763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4506097) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4440571) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 11274616843) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 13690830859))) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1990667) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16644202616))) (.fork (leaf 11543085091) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1531939))) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 11543273516))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543470124))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (leaf 14228611156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 1794243) (leaf 1925187))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1990851)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 13690953804) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1990875) (leaf 16108052592))) (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16644923512) (leaf 16309420144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 16644989048) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40401535092))) (.fork (leaf 5866057) (.fork (leaf 48861127243) (leaf 49666531917))))) (.fork (.fork (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 52619682389) (.fork (leaf 6505233) (leaf 6431319)))) (.fork (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 98))) (.fork (leaf 64) (.fork (leaf 96) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 110512261243017) (leaf 111610833232003))) (.fork (leaf 112710479093893) (.fork (leaf 113810124955783) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 130304812884133) (leaf 25841409253391))) (.fork (leaf 64324987412517) (.fork (leaf 34638307680295) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 118211393167559) (leaf 127008023109831)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59929625501773) (leaf 51132727140365))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 100949364644899552838074382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 141453323896928613806145684) (leaf 65427317907539))) (.fork (leaf 135804116066455) (.fork (leaf 119311441764553) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 61029942616163) (leaf 127008828350631))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 69826975162423) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4260151) (leaf 4292945))) (.fork (leaf 4260215) (.fork (leaf 4407755) (leaf 4489727)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (.fork (leaf 109962706092076) (leaf 109962840309806))) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 12550848566)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 15772074038) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 15772336214) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.scStep1C 11 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x35b015b202d90e6c066c8136618d808d9006c87d603d6703ac0dac82d6406b03ab306ac02ac8656412b002b3c3cb01cb206590d2c052c809661c580c59022c861602167002c0fcc83e642f300f330dcc05cc80e643b301b33e0598199904cc806607a641d33034c0d4c82a640530393383260126431320898009987c603c640e321b180b19e03181d19068c8146064641233008c0f0c838640c30343382860086438320c18041986060206400321fe80fe9f85fa01fa437d20be803e90ef4c1bd00bd219e904f400f4e1ee80ee9037486ba02ba602e81ce90674813a063a7823a003a43ed20f6807690db4c16d006d21d6906b402b4e1968096900b4879a039a606681a690534809a071a7c18d008d218690434003487ea60fa817a903d486ea02ea701d40ed4836a40b50335304d400d487aa41d500d53c3550155202a90e540654c0950315208a900540f94e0f2807290d9482ca00ca61d280d290294864a024a7f00940f14838a40c5034520a29808a070a4185204281829c105000521fc907e40be4c0f9037920bc901e40ee4f06e402e486724139003921ec983b201b2435920ac802c9c3990199204c90c640464c01903e920f4903a40da4f82d200d243a920d4805490ca4c129002921e4907240324e1a480a490124871203126044818490424801207e2783e201e2437120b8803890ec4c1b100b12198904c400c4e1e880e89034486a202a2602881c890644812206227e088800890f8483c201c24361305840184874241a100a1386420242402121e080e09818206824141202081c09e0c0804090c048202000243fe307f80bf881fc437e017e380fc077c41be205f019f1827c007c43de20ef006f1f0d78057880bc439e019e204f1863c023c401e21f700f71c0ee036e20b7101b80eb8c1ae00ae2197104b800b8f0f380738819c434e014e301380e38831c408e030e3821c001c43f620fb017b181ec06ec4176203b01db1fe0db005b10cd8826c006c43d630758035886ac415600563872c032c4096218b008b1802c07cc41e6207301b31e0b3003310e98834c014c4326304980098878c41c600c63868c028c404621c300c31810c060c4106200301fd1f07e80be881f4437a017a203d18774037440ba219d009d1c03a03da20ed103680d68c15a005a21cd106680268f0c680468803443ea01ea2075186d402d4406a21d500d51c0aa032a2095100a80f28c1ca00ca21a5105280128fc38a018a204510c280428801461f900f9103c886e402e4701c80ec8836440b20332304c800c887a441d200d23c3520152202910e4806488124618900891004887c403c4703880d8882c4406203a23068802888644412200223e1e100e11030886840284404230e0806088104430201023800407f841fc217e007e186f802f8407c21de00de1e05e019e104f0807807b860ee006e10d7082b800b870e7006708138431c011c300700fb083d840ec036c3f82d800d843ac20d6005610cb0c12c002c21e6107300330e1a600a610130871803186046018610430801807e8783e805e840f421ba00ba101d0c3b401b4205a10cd004d0e01a01ea1075081a806a860aa002a10e50832801287c3140114200a10f90079081c861b200b21019087480348702900c908248402403c43071003108688414400443c3840184204210c100410c00403f820fc10be003e0e1bc00bc101e087700370605c019c104e0807007b07e0ec006c10d6082b000b04398306600260863041180018387d003d040e821b400b4180d0075041a8205401941e094001410f20839001904348305200120871041880088386100210400821f800f8181e006e04170203801d81f06c002c086604130003021e8183a001a0435020a800281c3900190204810c400440c01003e020f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c01830001004300208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf1079a83c141eb11c55820082f441f5a05b5025a83c840992065105ac812c409e206c488cac2f440a260be30d0a8130c168605c305a68187415b605db07d982dcc1e560fab028583eec2f111e158258876240b251a1582898178c17c604c305a18187415b605db07d982dcc16b60fbb0ef083eb223cb0acb087283dcc168606bb05f14739608d214c505ae856a221cb051305a582b2c1f660f7305dd81aec0b2606a302f1479961fca05948b32c19340baa066c8932c100417a205130de2819a408d20f890fe283ecc1f560b5b059d87fe40bc60be3030e82d0c1db605db05ed819cc16e60af302c58142c1f7604f302c983d040ba60ed302d081a840d8a0fad0578815c409611fc5856d82edc0c391bc585a582b2c1f660f73056d81aec3ff2061c8b62c130c089212c585f1842140cd114c58ba281002318b0bdb07a082bcc09e517458334811a41f121d45829483d022a8b055d034a465161f660b73056d8132c09761245830e811a4288b0b5d02f1461161f5a061d0fc2c56e416b5178587a0866a417c51385828982eec16f60fd302c94461616e605728f42c3f343721168582b682c4c1ffa05fd0a44452160ac20f408c42c2f8c210b1ea1056547c161e2204e702fd8181a260b0fd105d8844122a0b0635030882d52220b060107e883b8417c20fb107db82fa4280214a1022347fe60a26058305c183b8a27f30b4d02a685da22bf3056505ca467e62df205950cbc82e522df30aeb02f583ecc16e6060b026d849e221f30ba7023383dec15f60567020b850041e051979820083b4415a20f2105d083d0224f312b90336471e6080205d50954461e617f6040707bd83bec1fce05270a0082c922b730fb3056d466e61daa0be502ca47ae61dca06948b5cc2c4c280212f0895cc564408d91cb98351852e6168605928c5cc15b4162605bd05de82c0a36730b61027744ce62c721fa902ca82e5416ca06170bd4458e6088a048502c283ce416721a590336811b40c9a04cd07a6863640b2a055d0a6c85da41f66063b059d82f0c15c514d985b083dda31b30513057583bac17d60fb3033983dcc1776053b035d8164c178611e88d2cc100417a2051305ad83d6c09b60fb3033982dcc17e605cb02158106c15b605f307c583f2c1636053b02f5812ec35d2059505ca83c0417020631059883d740aba045d05f2819941e920ae307ca814441786041907a683e4c16d2055507b483f8233d30f4d0bd0447a61da60ae28f74c13341e9a17688d74c100416b604db07d982dcc176605eb0f5445da617a20513030582eec38c11569820a8165232d30513056d8176c1f660b7305ad83eec0cda046d0834c3d3439011fa98ee48144a2f530401030a815741e8215a982f1866a617660fb3059d47aa62152061d056e84aa60b2a0b95030a82d941e8110a982b282f741729172982b287f2236530bd1028982b6c0bb60fb305b982d6c0a160fbb0914c19b408da04cd07a68718220530673027547f260a260f3305ee82e543b930aeb02f582fac1f660b7307b982eec09b606bb0336811b40bc60f4d0ef045d2617760fbb07d982dcc169605db030e87926087a19888b24c170c09911a4985d38119c1ef60afb05738105c2fe11f8987d0811a22f1304b102c982de43b1304050362456260d3a06688cc4c15240cd111898804819a23d130401028486a260802060902d482c3a29130b93058e87cc4082d1f09858982e9c1f4e046707bd813ec15f6044705a38105c22620b93020187ec228130f7b02a3460260a5204688804c57c41fba061c8bf8c2c4c0c2604130311869022be3066907ce816a223e30fbb082847bc6294214008b78c2c9c09f60b668978c2e4c1ffa0f028a78c528415cd18f187d982eec20a11f7185898184c082610210211810cc08ce0b93057d8105a2ce30bb302b983ecc16e60fab0c38c3eec21611071823c81b123f630b05058c45ec6172e0b19030c82ff41e5115b182b683ba417d20b9d036445ac6169604cb07d982dcc1776066b0858c41440d891f31857d8119a2e6305b9025c8107a26630b610337474c616c20f0e8a98c2d840d2d193185b08107a226304fd027c82fa22c630b1305d38119c33820f7b057d82b9c082e041303098158c33011dd187ee85d422ba3056707b383dec15f60fe702f38788225a30f2307a88184c15b20ee70fa8c13ec0b8d1751876e8187236a3051305a98154c15d115518f288159a32a30bd109288144a3ca30f7b079345946080205a5029a449460a9a0b4d0e88451460d0610810241441460a26053305998164a372305130776817b40b25159185e883b4415a2047107b8812c235230bd10289814b40c5a1891825882b340b251f11879e814f416391b1182c982f4c0d891d1182588164c1e160af3033d478460a0e0b0707bd817ec1fce0be70f10460460a260f3909d0818f40bc613e18229877861da605928af0c638408c20f1488f0c159c1ece0f7b057d82e9c1fce05e70ae04638617a205130575817ac1f660b73030582eec09b618610336811b434c30b4d02a68718609620b2d02c94618617a205f105f8812c22f43062d02c946e861f660bba89d0c3ce40c7a0b1505f182fac3d430f73035d45a860d36067307ad44a860ada1b210589452861ef60fe68c50c15b40c2604130291849023643061302098158c16c60b9307e182c723c43056d05898184c0826042302918608625020b928810c15b40c260413029184e02278306c505fc812c22b831c4105894670616260ba7023383dec15f6056705738105c0a06061302098108c30811b4185898159c1ece0f7b057d82e9c1fce05e70ec0469060ac60b928920c2d8c16391c418209841043083043305c9441060ada0613020983f0c270304dd058e476060c2611810cc0c134c1725118182b68184c0826059d0940c198c16391c8187e68164a29030673034d81ad22103056d0589815f41efa1a008980c3ff41efa0b928a80c15b40d06048305be82ff416391a01858e83bf417251c0185b98142a28030b13025981acc1725) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18848f5dc3bac1fd60673057982dac1d9615890772442ee08020b4b02b582bac34760bdb0579813cc1e8211ab031e819da347714730eb9811a40b2a183b87ae8187220771ddb07d982d2c15d61a1b033b4776e08020bd102898182c15b60bbb0a39841440cda046d0ead812c4159a057102c982f4c24b51d5b820082f440a260431027885da416a6125b836285ac40cd61bf303344416e08020b5b026d83ecc16e60bb3056d8132c0bd6147305ca8746c0cd204a107a04526e203619f30c0582d6c2b7212ea8d8dc199434e5131b82dc843ca3a3704010265817ac08d20fa102ca4586e0a1a1db28d0dc10041e72063d05ca812840cd1101b8dd5851cc25d615eb030587bac245515eb8835875ac17761eeb85b283ecc15d60b948975c2d6c09b60fb305b982ecc0bd6176b8e3c82e540aca061c8eb5c100420d60bbb07dd83ecc16e60b4b02b582bac0ae611ab07a0441ae17a205130828848a2375705db0d94876ae16e611f08ad5c2f4434c2051288d5c100417a2051305ca816540c2a0fa1023482ea40a8a069d0236819b40c3a05db0d9482dcc1dca0fbb0d30468ae165a04b08915c10040c16050b07d982dcc16960aeb02b98176c1e82147305ca816540c2a0fa10a7946b2e0802108b0c058712c36961f8b03058552c0a151b4b820082eec1f76154b87d982dcc15d6057302ed83d0428e61e648e25c562c3f160bbb08c583eea3f1710510336841443522046c8ec5c51cc2ce5158b83058142c23170fb305b982bac0bb6147305ca866e431170ae5030e4422e08020b5b026d83ecc16e60bb3056d817ac28e60b9502ca866e41fca061d057283d0230170bd10289812340d1a0bac8df9c128416e605eb05ca457ce1eb204c88cf9c2f440a26048d0346811fc175a1f850a39453ce0c3a069d05d4443ce161a16d309d98120c38e614508eb9c2d2c15d61973833481a7417291e738a3982e522ce719b9030e469ce0c9a04b48939c17742ad11c738a7887dc228e7043d02ee8187220e7048308e981a0a2f670483098081a0a276715330589476ce3166068302b383d9c23c20f7b057d843e41fce05e70be9462ce3682057d07be85a1409051b3387e783cbc2d621e888a99c2e9c08ce0f7b057d8159c15ce0417024181a0c0c2604130269861022fa7056d05898184c08260b2303118608223a70f7d02be85a122da71b410ae88478421f11cd38289811ac1e761da3036247d4e089206688ba9c144c08a605430c224754e0a260b4b056583ecc1ee60adb05dd81aec0b260be302f18150c1f46061c8bc9c19a4089204010334811a41f120fc905e48544a2d27057302658176c0cd204490c894624e08020669023483e240892062902148544e318a061c8c89c53140c39111382008144c1ffe14c30b6287b0c30c6060905848145c09021e8905a583d2c09960acb07d9819cc16e60f7305dd817cc1f96043b03358136c0d7605e305f182d0c0b2605d3076981b141f5a06790326819f4082204e88c31c185c2745106382ed82dcc1f7517a385ad8651409b513a3826b8568a3b4705d302f14568e394611e507b0873923d47051302c9818140af206c48e51c100417a205130de28187408d20adb076d8176c1f66067305b982cec0a96062b07dd8178c17c60b4302c98174c15a60ba309328138415c2058107f482ca23d870fed020e816dc081e05ed09324530e38da174302db8103c3e591743820082f440a261a0302a0812440b220b91078085d7416760f3b035d83ecc0ce60f73056d82eec16f60f8b059581a6c15960beb0334811a43eba0bb502da81a740a9a061d02648164c1eba0b5d032e83d640b2a0f05025683f4a3407040105e88144c26ba04410580816040a620f310bae82cec1e7604bb035d816ec1f66067305b983dcc15e6064b0295816ac1e360adb05dd82dec1fe60f8b0595812ac0d36066b026d82b2c17d6040b0334811a43eba1e3d02a68164c367a0b6d07ae82d740c52065d02648116431aa0fd3078283d641e6a06948d9ec18740a920b79036283fe40bf20b288f1ec3eb437ba061d02a481a741f6a04b502a8814d416ea0ad08deec144c16da062907e48132429ba0bd307e681b142ca20b5902da453760a2605930302841c23ebb04c30b2445d7617c604c30c8644d76229a125d07d982d2c1676046902f182d742329125d828982ecc0c160f1b056d82eec2fda159d05f1869b42971159d820083cec097606bb033982dcc1ee6069b026d82b2c17d60fad0334811a42c3a0f41029483e840c3a069d034a45876080205130590812840d6a0fb5029a82d0c390117ed820082f440a260b4d02a6812c40b2604050d3683cec097606bb033982dcc1ee604ab033582b2c0d8a0669023482de40a921e6d8324875140c391a6d82f181a8c23291c6d828983cbc3d120b4b07a58132c15960fb3033982dcc1ee60bbb0255819ac09b606bb02f182f8c168605c309ba47cb60802114d0b3a817b423ca0669023482d740a52065d02f182cec1e7604bb07d9819cc16e60bb3030583c6c1776069b026d83d04164204a10fa683eb40d6a0fb5029a82d0c3d091f4d85e882d340a9a13f9025886e44080a138488a6c100417a205130252816940c7e068102768643416760f3b025d81aec1f66067305b983dcc0c160bbb07c581a6c0cd60acb0334813240b860bb5025a811c416b2054d0f0a464360a2605e305f182d0c0b861ef50264819a416960f4b026583ecc0ce60b7305dd812ac0cd604db09ba47bd60a260b8b07c58112c1f66067305b982eec08d60f5b035584dd60b2605d3076981b141f5a0b4d05bc459d6080212b508ca82cec0d760fb307b982ecc15b60acb05f5818740cd2046908dac1a74169216b5834a83e841e8112b5820082f440a26058307c18110c1eda1ff90de282cec1e7604bb035d819a408d20fb3033982dcc1ee60bb3030581a2c1f160b2b034d819ac09b60beb0e2a82d34096210d507a086d541f4218d582568165221ab040105908128417691b558200813241e8206a107d0816840d2a) (ReplayFast.packedGroup 6 0x186107888142c17f60ffb030382dcc1ef604fb02fd882841fce064702738165c22620afd0b5c4af8608020409058b82ddc171e064f02e7810bc095e21e098f0c2d740c3921e18c308182c0a160b0b07d982dcc1ee60b4b0575815cc0bb614730334811a46d42061d1e60875127ec32161079c8125c7ac23b6187ff8ad861f3206b699b0c2f444ac205129eb0c3ffc0d6e0ad714b0495861f9a042d0e884a586654205b3033b4858609ae0b37032b8185c44c126618bd1879fa74c30afd030887c141e0522619a5081a141f0a06370d9982edc20a216b10b3882eec1f76047b07d982dcc1ee60b8b05758176c28e60669023483d845343169311508da840c3a3cc102644da86236a04009350c18040b820bc11950cdf040ced22a1820085d240c921d449a50c125c714124a19f4082eba71430ad707ff8ec840d6d20a182ed851cc2d252f21859282b6417b205589d90c3d8466412b21978087d4a664306371ba0816cc1f3237c09a90c2f4415b605db07d982dcc16b6050b0d1583eb26c430bd1056d8176c1f660b7307d58142c27812c2185b98176c28e52421877c817240d8a16b1023483eac2b7214729be0c18041fa20ee102f082ec41f620f3707db83b5c538239c187f883c42538306071b60817ec0a7a04e708394db0617f6060707bd817ec174e04e710604f30608020acb05f5811a40cd20f5d025081a524183056d083983cf41639374182008144c7b0205090797812041f020aed05f686a240b5e0b4b07a58132c15960ecb031e8444c1f66067305b983dcc15e60f6b05dd82dac09b606bb07f583b9417c605e3034a814540b460f7502c98114c1f593d8185db8fa040ced358185e88144c0b260ecd02e9815c40d893e818200818f42226240116008bc040cd20469024e82d2417c60b3b035d83ecc1ee60bb305f585ad25e030bd1028982d2c1e9604cb056583ecc0ce60b7307b982eec1f36066b026d81aec17c605e302a18164c1da605d307d681b140ae20ecc9600c1a741e3a12c49200c5e8c3cfe04690bbf877fc0a5219df030e856e40ad51dff8200852fc1e820bb3027983ecc15e6056b059d82f6c1dca05e30aa2818722eff0aeb05f583ecc1ee60adb035d851140c391e7f85e88144c169604cb056586f141f660b7307b9843940cb6066b035d83c4c17c61d530f5fc194c08a606c507d6813c41e5914bf8e9f819a415961bc507b982d740d7605e28e9fc10040c9204a1034a83d740c3a0adb076d83ecc0ce6063b059d813ac17c605e3028a82f0c1eea17528cefc10040a020fa10f5c45b7e0a261b2f0319816cc22be0fed020e8160c0926040f07b6817b417fe0f390a074457e166e116f0cfd8135c20be0ef705678416c3015105f82008767c0aee048105768663a3b3f040105e88601c3c3e0f0103188143c0c7a11130ba78673c15d60beb07f583ecc1ee60af3056d81aec1d9612448f0fc2f440a26105b0336811b40cee063d088986bbc3ae6124f0ba783ecc16e60571056682eec0cd61b108d77c10040c7a11130d038673c1e820aeb07f583ecc15e60adb0765860240c39116f8a3783ce41efe0b3f0287816bc2035146f8200856bc094a06a5026f82cfc1e2a063d0fd4456be3d5e0ef705678526a3d5f04010857852bc0aee04810cc7452be2036112f0287442be15da172902878406a365f06170ec744cbe2cca064d0332852041eb5112f8289818f42f46066d023683d342672061d056d8176c1f660b73059d83eec3bc205e28ce7c2e540b2a0ee502b582dac1f660673056d83d2c0c3a0f5d023445d3e249e0b73026d819b4289e0be3035d83dcc15960beb0cb94493e099605eb0cb94513e0a260f1d022982e541d9a0eeb033983e6a3b1f04d7078b8483a331f05af079983ce40c7a11130f4482d2c1e9604cb076583ecc0ce60b7305798182c17760b6b026d83fac20d60ee505ca4483e1f6e0bb70ebb4503e25ee0401031e82f8c378a0b3b035d83ecc1ee60bb305f58686c1e8116f78b3285a84363512f78200818f417c61bc5023481aec1f420f7305f5816523aef0435059b86b2c2936063702ab857ec27ce043902a2816140a720f9907e882c4c3b2e18e10a2b852dc326e165702c683e34097e1787030f452de08020501027282e541e2a05dd0a39874de0a2a1029076d464de0802122b0bab83d0437ae0fb3056d851cc0b2a0b95030a83d940c391bd787ff83bcc16960bcb02b582d6c1fb6066d08d581534169a043d0354819f408220ae88babc2ecc0ae60fb305b982d6c1f76066d0ad5811b22caf0f37076b82f5c2c360f968a2bc7a5c24e6122b090b851cc0c3a0f6505ca4765e0a6e0f3702eb8465e21e60ed68f4bc7c5c0c16050b07d982dcc15d605db0a398585a3e2f12170a398585c15d605eb07d982dcc177604db0bf34585e24e6188b05ca4485e15b605db07d982dcc16b61fe787dd85f9e0cda1f27023644f9e08020fd1058983ffc20b618070e93814043bb60fb305a582f2c15d60b9b07ed868ec1db605db033982dcc09d6050b07dd841440cda046d0226856ac1f321f270a4383e34097e10c70bc3857c40cd2061f028a810f41e2a05210da8819f4310e0ecc8f93c2f440a260fcd0216862423a4f0401091583d043b0e043d0a3982b6c0bb60fb305b982d2c0ad60aeb07dd841440cda046d0226817342b560ee5078a817941f4205a907cc85c1c218f0fd1058982e341f1a04bf05df816e4161a1787030f82e241e3e0f2307a88184c08ea0ee7027d81a9a2f0f0afd034185bc42a091d878e8d82dcc1f7610510336811b42b560f99029b8521e1e6e1b068c43c2f440ce20571057445c1e3a0e1b0782eb84c6c1dad1d0782b682c4c177a0fbd0c5c8554409a91a078eed83ecc16960aeb0d0d4601e176604f307d982bcc16960aeb05ed868ea2bf711fb0cfdc3ce40ced11fb82008416c2076122b085d83ecc17660adb05dd83d0428e610510336811b427f206770fdd82e5417d60feb07b982bcc0d760ecb0fc4860423f7704010f5d816540c2a0fa1030e811a41e3a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1899fcc180417a20bc107b08185c1e2e0657026b818dc166e0bb702588182c0a160fb305b982d2c0ae605db0a988ade408c220091050851cc1f2e0597033483d441ef2058918d44ade672120ba70333899e454f20f7b077d8165c1f2e06c705738131c7b712e7982cf83b7c30c1267982b98816441412a79902c89bc264f31671102c489e61ffe0fbf05fa811841ffe3079143cc2d840bdd307987ff8e36461b206bf07ea8e5424f7305b3056b88ee257732b29102c8bf6247730f3716dc4f6e61ef22fe896dcc3f445bb230b9077a83e640c2e3ab90358816c40bea05b91e8c4eae60b72055707db814dc1ec20657059b82edc08c22828945cc2b547bb130b99d9c854c241730b7307dd8dd625e730ad502ea897424e730b6107d74ece609520b37032b814dc1e2e2d3995ec8155c1f320435121c83d840c2e04d7031b82edc1f6e05d71f8c88164565205b908cb8f7a417f52439830b83d8409ae063705db89a845fb324f10dd583d1428e63a6895ecc2b540aae0f99120c4f7660baa26a096ecc3edc41b206bd032b82edc7db131d9856a8175450d13ed9830b83d84166e063705fa8135c0d2e0461078b8b36661b238d9021a8e54271b305d503328fd6261b30ed50d65483661f323d589facced6437561e729bacc41446551275999ac8100276b30aeb0c788638266b304a5035283c527ab30637152c82b5417ea05d5076a814dc0aae36590230899626cb304a912e84996672a20faf100c4a966176e3858992cc19340cca132f035a841443742049a9c2cc185c16c204611bcc481665ee204009fccc15cc3b5624a89bccc2fd453320401025281a9416ae069f02ef811bc2bc20f450b6f4a6661ec2065707f883c5c0c020fd10770817840d2e1d77034c812640b2e0b97021a8a7c41e21289987ff83e640b3205ee9f8cc18041fa20ee102f08ed8473812b1987ff82cbc0b660bae9e8cc18041fa20f9102288183c15ee0ff119f4817427c330f4d07c9811526c33051302d183e8c5433059302a181872443330d102894f0660a26066d09f0811b248330ed502ea811844031301982308baa2403339510777897425fd30f51079183f8c15b20f6302ac4cfa60a0e32291ef4c3dec174e39089af4c10040d0a0f85082885ac42ce20bbb07dd811ec1f660b7307b982e2c15d605db105089bc428e6066902348a6840d5a3b69025082d24307604949db4c10041e8204c907d081a7409292d69831a8153a6ad30fb305b98136c70d12969856d8176c1f660b7305ad8142c1f761f8a9d34c6eac565212eb0336811b43dd20fb3057585daa70d30ed51d544a1a61daa39509834c144c17660573027983ecc16e60af3059d83eec17b61dd105f18178c09860b4315a84a6a60986061c98d4c69246c520f231b944baa61e7239289b54c2e1c61520f869d54c182c17761f8a9954c142c09b61fe69e54c19b408da062d1454492a60ae61c010bab4a2a60a5a19509854c3dec15f60fe707b38e7426e530ee70fa883b6276531c79030e4aca61766057307d982dcc16b6050b07dd841aa72531dd108c48f3c40bc60469024e8c7826c53056d03098104c164612409914c141c160e0f7b02fd82e9c1fce0be709504a0a60c020fd105fa817d41dc205e105f083c5c09ae0637026081b040bae0bd71044854c4095225491c8482e9c1f4e0467033383dec09f60afb077d8141c1e0e044703638109c15ce058705a383f1c082e04c715a483fc453112b49857c81714178a2a091c048d024671125498b18862843c220ae707738179c1ef604fb057d81a1c0a8e0f4705e38121c0c8e062707f88a62415f205c51bc483e5c0a7233889bc4c3d4425a205d102ec8156267130f970ad88165c41420fb905b9819ac30e12989859282ee44d120457031c8f2242f61268987b1813441fb205d1026c8196279130ef91210817242d62105102348b0841f7520898a98812640d320b9702cb87c24721218a105738a4241ef60b0502018ea4272131f1102b64a42616260ae7077383dec09f60fe70323844c417252a098589814141ec60b93021183f8a68130639029c8147a70130f2307a88bc841fc52009829c89bc27fe337f108288d7c26fe30b5b026d83ecc16e60adb02f5851cc2bf21d8a9af8c144c0cda19e902364a7c617f6060707bd817ec174e04e70a8049bc6080214730f24819a43cda04689e78c176c09761dd105f1493c60baa149a9c78c15e408fa0f529878c85c46ee2046115f04bdc60cc214849bb8c10040c7a24a10330815845ae22a7107a04b5c61f322971023089f44676129719728811845a612171878c81a6409322e509b38c144c15b60bbb15a84a9c60a260bb302b983ecc16e60fab05cd82d6c16760fbb05f18178c0a8604c302c98d6041da60fac99d8c10040a2617431b9885e8c3cfe0669023483f241792061d056d82f6c1f660af30245818ec167604f305f183d040c920b21031082f0c0ca6045305b88d8826e6304011780819a408d2049d05a482f242f092d3185e88144c2d2617a30f3f8624c2b460b730e7282eac0cd6045b07dd8187441a20adb076d81b141f660673059d8734c17c605930f51813c42ea527d18b4982dcc0a16186116e8899842f252dd187ee85b14564125d189988a74273a317b305894a7460c020fd10770817841f6e0ed7034b8ca44738232d185fd8181c1ef605fb05d383f9c09ce2d510a284c3461e863b509068c144c0af2067902c983b346a413b5183618ad460b2606a3030e48d4617ba0add030e4b5460ada0b3d025e82c7272a304a9124883c640d3204991bc84b9460c02056d07ff83c2409120689059782d3c091e068f030882c4415fa060302f481464281204469bc8c3cdc4f23060107e883ffc0bc20be1035b83b5c172e0597030182bf455220f031d308159c178a0f7b1d48c151c16312a91821284c1265230fc50212818940a4a18790788492467ec20ef1032283cdc166e0fff02ab814dc56c2060107e883ffc1ec20ee102f082f840c2e0f17032b8135c0c6e06b705db83edc1dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b698b6c3ce450f1216d933682f3c6fca0f390d9c499b6775a37ad1e3683bfc1e7227149e36cbad45d2a0f39030b8a2641ec2306d878b8135c176e2fad9bfa83b5a6f5b0baf079c874c2775b04e31d1a8ba344f720b7707c78193c085e062f025788bd2635b314d02f882fc4168a0bb719a682cdc695a0409058b82ddc0c9e37849a56c2f441ffe392d025b83fdc0a5e0fdf02588182c0a160fb305b982d2c15d6057302ed83ffc680a28789c96c135c1e2e0435079b8185c645a053702ab83e645b0a2f389916c180417a20fd107cc82f041ec20ee102f082ec41f620fb7033b8fc640962329105fd8181c0c160b0b07bd817ec1f660f7305d383f9c09ce0ef3028d8126c16b6057b030d8e42428a20ed71b42810040c9a3d150332816b4179a336107ca8ced471e206551fda83ed2669b0b37030b83c5c17a20f61026b812c465ca153098a6c185c1f6e0bb7020083ffc609a0b4102048145c1f9e052f16ea8a1344faa2d691b064a13615aa3a449826c3ffc421a2e8d1dc683f7c15fe22789dc6cd6341f1e064f05e7810bc7d1a370c9ac6cec544f722635135a8df94521a3e8d85ea8da325d1b0b1719124da364e1a30650300815b41e120489058b8193c085e062f05d78dc3465ea0b99035e8eed40ad1370d9c5a82d3a4e1b350d058b8193c085e062f05d781ae465e9350d9d8a8c8944c6a310c9486ce2d40b7d310d915285cc2421b0b3707b08135c4c19360d87cc8d7d24c1b380d118a83ffc0d7e2879183483f545bea20591ca84e0361f32231515fa82d846fea386502b74dfd617aa39f493fac157c17aa35f495fac83941f1e0bcf0317889d25beb0ed511da4d7d61e2e04d71cfac14dc2a6204a91b7a487d675ea3a75177acb3d464e936f582308c3644cb13af5876a8f1d44f0932f58357889d245eb06af05b0889d259eb0bd1028982ecc08e6057302798c1a41f66067305b982bcc1f560b5b031d82cec0ab60fbb05ed8774454e20be302f1818746c322219035187afc17853a75834c812644f213275902c8819244eb37a507874f1d617660573027983ecc16e60af305ad82cec5f693fb5821083f825f6b0fbb05ed8774443693bb585c387bc46d5133b59f0c8144a476b29691a328f2a446a20b5b05f18178c1f663eb490dac891417c53eb582618ab925d6b22b5024b8ead24d6b27b9032f4ead61ffe06b707fa8c192456b0401145a819040a8238b4925ac9ee40a1d38b582ea8d752516b0fff199a83f5c159e05cf026f815fc5e2a0f39114a4ccd60baa3d34919ac3ffc63293d359c1a8c4d41e723c3502c781a7c6ba9313587ff8e8d46baa064f07ef898d64f720b3e9d1ac3ffc0812052f13dc816ba786b04611dea811b4606a066c9c1ac3fb4083a35d4981ac3d843dd20fb3057589d644fab0f171aea4ef5609b60b7302f589d646baa2dd585b082c3a6bab0f6114ca8be547f2a0f39031e8195c08020513142a8160c1f06044303498103c1eda05ed0ffc85bdc378a0b3b079d812ec0d7605bb07d9819cc16e60f73057982ecc1fe60f8b05958136c17d6040b102c819b433f20b9502ca8133416ca0f4105a883e8425ee0fa905c281a642be528559f1283bdc712a180a9fcacb65477292f9585c78173c095e3fc49dcac3ffc0bfe0ff707cf815fc6c492d95978a8dc544f72045f16b24a656652a2e9498cac2e3c1f3e27b9022f4ba560c020fff02e08c1940d6d2a95835c8f112652b0617114acb25416c20bee964ac195c6aca0b6107b74e25616b60fb305d982b6c40b21ae8978ac9ee41efd371593dc82ffa4e2b0b6105774ec564f720efe958ac11846bd21930918ac3ccc6ac93d1587ff8e8541f1e0bcf031782cbc0d5e0baf158c83c3c173205b91e224e8561ffe06b70d9c8a2644e72241505b083bba482b067702dc816cc16c20fef05b78e0145e0937e593dc813fa4fcb060d11a88178c17c621e5025188494094e049f07bd813440b4e0af490f2c178c17c62219032182c7c1ea206749572c2d0c6ce132e582898142c1e160b7305798ce9479e22e45033d872e241cb04a90e984fd960c16050b07d982dcc167605db11a88178c6c320be296b2c12a44949356587fa8175408c22e650c308e9a4365223509732c182c0a160fb305b982bac0ae605db085488d4476513465859d8d5a409753865879f83fd47f49306593dc819da40cb30d91f404fe9660d22059166c4de96774a043511d24ee960a8a0f451e524ce960bb6214491d2c3d54494a39a5027183ce461e139a585d78ac640b723245186c8fe141daa205907a7815cc41723d849152c118459b13ca5834283e1464f235e89252cc4940c660f331f92817547f893f25820082f441ffe322502ea8aee409220b91027b817dc17ee0ff702878c9645a71312582ea8f892424b294502894f896744a28251b12cff14644a2bb89d12c3ffc784a0ff69912c3ffc4c8a04b69e12cff14504a27b913228143c57712825879c818f43f5237c49fe2c2c5c16ee2bb89be2c3d8408020bd115dc81a4417220b811d628871408c217291ff88418c3b1521c5823085ca4267205950e9b81872758b19691ba283e8c0c3a0565058a83dd408da0b5b026d83ecc16e60bbb1b0c8f3c26e8b051302f182cec09760fb305b98166c177604db027a841a40cd92945823182e8c54312145825d877440bc52e4582ed8a6a479e1264593dc811da748b0ed502ea8c91608c239509122cf0640bc53c4582718ee140c0205c113dc81914168a2d850a984fe161daa3f9913c24de16490a1d3093c2c816435953b85824b8bc14690a05751c024f616700a04ce96c2c3d840c2e0f17032b8135c0c6e0b3705db861846d0b060b028583ecc16e60b4b0575815cc0bb634049a42c17d417ad24858322861847e0a050b08c2881627e0b0b4515f04bc164f72064505a283d840c2e0f17032b8135c0c6e0b3705db8175c30c2060b028583ecc16e60b4b0575815cc0bb60bf50a988816451721a3a9a02c816463b21a3a9c02c1804081a049713dc817c417e2064505a28cfe41f82) (ReplayFast.packedGroup 4 0x743a0ff5078b8135c0cae0fff1d0e884f40bfe04b707fb815fc15fe316d07ff88b74168a186103058142c1f660b7305a582cec0bb628791d0e83ccc6031213d994e82cdc176e063707e882ec41f6e06011d0e83ccc6fba0645079c8bad40b820f61030b81a5c17322fac9beec8b74168a0497030083f4462ba0f610770817840c2e0f371db08eb740c6a32911f8c8cb445b0a06969d6ece8741e663565076b48b760c2e0f61024b83ffc0d6e0f371d0e83ccc56ba04a91eae8d574086a0f1910fa4ad767aba069705cc8c1b27abb3a1d07998e2d26abb3a1d079983fd475ea2ef498aec18040ada0fff180e8e8741e660f2505d283e9408ca051d07ab813dc089e059f076f82f7c087e053f05af8ba740c8a2e7903058142c1e160fb305b982bcc167605db033d83fd47eca27e507af4ba761f323a1d079983fd4716a27f4994ec3c34086e05f7076782f3c173e0adf033f82dfc623a064505a2861840c16050b07d982dcc16960aeb02b98176c743a0ff51a0286ce2623b0f991d0e83fd4743a0f331c5a8beb2743b0fff035b819dc0b660537079b83edc0aae05b907cc8f112603b0b3505fa83ffc7ada06330799815141e8a04c51d1a8ba34466a3ced05bb83e3c0c9e05cf05e7810bc0c5e0b2f025781abc175e0f99154a8cbd279db0fff12768ec5415fd24ed97b6892d44f722f151b8a898d456292f6d87ff817fc1fee0fdf02bf83ffc794a28789eb6c195c0c6e0fff18d68191442da))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = true) (b69 : f 69 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 97, 99, 137, 139, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| neg 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 137 ||| 2 ^ 139 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h139 : (2 ^ 139 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h73, h97, h99, h137, h139, h145, h153, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 139/2=69 by decide, show 139%2=1 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem Packed32Bank.L0Proof : Packed32Bank.R5.H1 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b69 : CertH5.Sinz.extAssign p w 69 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (4, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 4 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b48 b49 b68 b69 b72 b76 b96 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6b602cf4067a1d3c0d3d029ec3278127a013d0f1e071e818f70d1e051e808f43878187a043d860f020f415b2003c1fdde02d80fdd0e6c85f701f7437bb066c026c8636417b811b203ddc3bb81bba00d902ee0fac867760f5809dd00ee87b703b77c0db835ba0add016e0e6e83376075804dd0c6e86d60237401bb82d607d741eba0358075d0daec3ab016ba0d5901ae02acf0eae0cac8357412b002b21e5981570396432ba0658095dc34b014b202590e2c062c8057604581e5d0c2c821603977e065c1a5d052e80970016438bb062e022e8617410b83f32005dc3f381f3a179d03ce0dce82e760f98179901ce876703677816706674133a019c1e9d03ccc1d380d3a1a9d054e014ee1c9c0c9d024e86e606274113b004e05cc87c741e380e3be1b1c0b1d018e8747034740a3b0c8e048e804743c381c3a061dc3438143a021d0e0e060e810761d98181d040e800707fb783fb05fb40fda1bec0bed06ccc0b303332099900cc0f4ce0e9806990d4c80fb02a6405330e4c064c877b41bd80bdbf867b027b4093218980899004cc03d83e320f19038c0d8c82c670f76018c874641a300a321919824603bb4023206ec1e19e0e1806190d0c82860086435db0e0c057680bb439d819da0c19c083009da1819040c0c76800661fe808ed007683fa07db7c2fd01eda076d03f40db682db6036c1be905f480fa075b41adb815b065b412da016c1e6d0ef4c1cd80cda1a6d05360136f0e360636811b430d810da006d87eb03eb42f5a0de807adc37580bd219e900f405d681ba60ae803ad0ed6863a023a7e0dac05ad0cd682da00da4135b00d60f5683ab40d58355a0aadc34d014d202ad0e560656812b618ac08ad005687cb03cb781cb06cb438d20b2c0c690234c065830d2086900340e96e0d2c052d0c9687ea024b41f530bd403d4804b43c581c5be062c1a2d05d480ea076a4145b01160e16830b408581b52182dc1058005a05a90cd40fe683f3617cc07cd0de6826a02f3780f30773403520dcc05cd0ce6c1398039a1ecd07660366e1acc1ea9075482b301aa4059b0e660666813343198119bfc3550155200cd0fa60154872a60ca80f4d025481d306d34169b862a022a4069a1d4c00a90f94c1a980a9a194d04a600a6f0794039486ca416503c9a0e4d80ca074a40c9a1a4c0a4d0126e1c4c0c4d0226861302134009b0fc607c6834a40f18371be05280b8d01c6864a024a43b1b00940f14836341c500b1a0629c33183452098d051400c6808a61e8c0e8d0e1481a306a37830a010a4305208280a8d0014c3f901f9217c903e40de4e028c0bc901e4872303234091b0c460ee4837241118011bf0f8602e483c343390139201c981c307b241d9206c81b0d0d64e0ac802c90e64833202c34061b02640e868632411901a1bc01900a1a190d04860fa483d260748010d0da482d200d270ea406a4815243290129201498792078341c9206481a49f0524070680924389018920449818306124341a0a0c08490106e00481f890e0683e201e24181b0dc405c480e243b101b13c0b103312098900c40f4483a26040c06890d4486030203705440144872241910001a0489862207fd41fea17f407f5fc37e811120bf501fa0efa802260df41f090784817d067d413eb807d07bd40e121b080b090184c3a101a1205090c840484f00840f0483bd41c100dea060986820282404121af40af5017ae1cf40cf50e0483020102409eb0c0404048002431e811ebe00f41f7507ba87fc03fc42fe303ba03f886fc417e007e21b75c3be016ea03750eba06ba815d61974097506f8805d079d7839d017c433e206741a75053ac04e838ea09f100f80f78e0ef006f10d78831d011d430eb043a057880bc439e019e3f0278003a87ed41f682f6a07b5863c06ed411e20bb400f10fb8e03b41db506da816d066d4136b07b803b886dc416e006e3c3ae0036a1eb5075a035a86ad60ab402b506b8815c065c704b800b8879c41ce0396a0cb5812d062d4116a00b40671f0d380538809c438e018e2047187cd03cd40e6a187008710038e1fb01b3507d885ec01ec4376305d8059a80cd43a681a6bc0a68326a093501d80ed8836c619b009b1009a878d038d7031a0d1a828d40468386a0c35810d006c43d620eb006b1ff0d580c1a820d400683faa0ab180ac03f542faa07d41bd505eae1cb00cb1025880f5077541bab02ea0cea82754316003abc3da81daa08b1036a005886b560ad41f31016a83cc073540e6386cc02cc406621d300d310298c19a809aa19310c6a046af803507d541eaa093001310f18c1c600c6207550d180daa82d5701aa0eaa8355414600462055586550255402aa1e541c31e0c300431072a81950695414ab012a0e2a860c4106018ab81150615410aa00541f9507cac0f28372a0b9501ca0ecafc00601b2a1fd107e802ca86656099417d100ca81f406f4417a380f4077443d2a0dd005d10ce8c13a01d2a01d10f680768f034a036886a54152835a20295872503254092a18940ad1c05a039a20cd102680c688234600d00895004a87c503c57c0e28362a1f5107a803a886d460b5003510ea883540154432a382c502544062a01501e510728c3a280ca20d150d28028af0528012887144322818a2091581140045430a21e140851c1c280c2a1a15050a010a8705600500c15020a860507e47f07c8040a81e44002837220b9187f903f942fca03901d9106c8e0590199103f286f90264417cb01f200c8877943d201bcbc0bc81d2219e5034804f286a460a9002910e488079032443dcb83b901b9435ca04900ae50172c39c819ca04e50c720472f86240039411221f640f6503b2c36c816ca009101b20f8883c470eb206b281c440ac832ca1b1182c400c443a220d100511e096401650f3283990199434cb053201328719418c8322382440119402221e100e110c32c0c2010ca00650fd20d08fc142004221c1106080208860460fa408110bd2800407f841fc381e905f840fc21be00be101f0c3748174a1de101d20ed2f06f006d2816940bc033c219a582690278403c21ee00ee1c0dc035c20ae101700e70806960ce004e10c7087a902387c01c01d4a06a50fb00d5283d860aa402a503b086d802d8406c38758072941ac205600ca50252c32c0314a08a5005204b0f00b00f92879841cc00cc20f258698029840e4a1b240b25c06483a4a0d2502920c928249602601c610630804907897f838901894344a04600a250c30c10c0044a00610fd00e1283097021207d0860941048004a17a181e807f141f8a17c407c5e1ba01bc505e282e800f143b8b06e202e2867140740138a1da1c03883d8a0ec506d003628168619a009a10d62806807a87c1d40158a02c50e62066281a861aa004c50550863100a843943823103284018a1f440f4503a2c3688094218a105a201a2f0ea206a2815143288114200a1825107c84028a1e440e45c0c881e421a4503900d908291602441c450622811106117e0b2008450190801107e143a4306900290864841f0812420121c0f08370a0b850f10071080e161d8406210d1082880088787080308408420d84182102c2c3308130a0821001000c2e1fc00fc10be081f006f04178301e00f42877041b800b83e19c009c100e087b003b041d0b03420d4282a1405080d821ac1c1580390a0c8502420c4282216008402c10e6087c103c17833001c14360a0b0403050e82c1a080a0a04c10c600460e00c0190504828041078140e830da0070282d040c08340bf828100814380a0c04040501a0c3a80300a0d4102a00ca08250700a00f208201400083ff20e41819003fe42ff207f81a41e1bf80bf901fc877e037e40bf30cfc04fc807e43df01df206f9c35f015f202f90e7c067c8290604f818f9047c803e07de7c048038820f79062003bc86de60b7803790ebc835e015e432f3825e005e40882184008410020c3f001f021e7903c0073cf033c0d3c829e404f038f21b81831e011e430f208780079c17003f720fb90bdc03dc86ee603800bb901dc876e036e7e05b81d8106c0866e026e403730f5c075c806043d000d721ab9c15700d0202b90e5c065c812e618b808b9005c87ce03ce781ce06ce435020a800281059cc06703a720d39029c0c9ce1c800c810240824e0620402730f1c071c818e434701473e02381c39061c810e060e410730440004087c041e000e021b01c00703fb20fd90bec03ec86f660b000bd901ec87760376781760676413b201d819010480c02003c020e010f6c076ce06d806010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5317e4c5d6c174d37c98b3987d2c2cb13bc98439879cc18e6097304158766c789135c98b0187a624b930c010a6c826843eb131c98f42824a429d22ec98fc58212c18e616730a6585b2c459316390f9c4f326154a2cc98639820aa699315810639821ca7193158505524a3263e2617130b918fd2639c61f5297a4c7eac13d608750ff682c546a81334985298b18439d53d498f5a8b1c25a930ba905a2885224a93156d0b4c856643aba15a890a4c7a14125214e91b24c7e2c18960c7304b98266c14563c49923882a92589316cb0b398212a48931fff054b831f4106d30498f0282014155d3f898bad82f1a5f1316b70f71879da4f131e0505028263a571308610aa04ce262ec2090e91c4c23c419261f0506428a0224b131761059b4e6262ec20a9694c4c30042ec20c8f0f478ec443f4215409344c5d84131d3a8995208571a5513097306454ca263c96174b1d044f22612e608ca9644c21c46111348985d482d1418f138898501879142b3130898ef1827142ef215650422878e24e130c930ae382f1c6f82095b0bad8329c174e17130f898538c768131098b9e8afc2421314c50b2c4f8262d1616730acd4d8262f6215409304c94843a853a098bf4821625413162704938256c2eb615a70b538fc8248131d430ffe8e90250130c2f1804c2a8c12621f130edc8dfc6154e27f18ead857ea77e317fb0bbc4afc62a7a1fec99f8c7dc411261d8505c28d8426be309a30419497c63b0a0aa49cf8c59cc3a9529f18ff482c6263e31f710449854143a0a0aa49b78c74a43fd926f18ab68324c3ffa0c03054e87d4c195a36709a78c5cb4141124f18416820ca71e3089304e985b4c2e3120f18a71872ca7ee30c010ab0831842a812771851582a9276e32d2106004adc65ce2162699b8c7dc411261f890f96879c414a62c6106054a5c63eba0a9c98b8c7dc444e208929f38c756c2af52e7184ad8311a6ce309e30b41872ca74e317850ae94a9c6100208e5063a489c62d9a1ecd1b084b1c6168632410ea1491c6112616b30f598294a60e30c930f898a7844e821e429bd8c224c29da1ced05294aec610021fff0eb282d942bce1e570aab85edc12de171f064f82a7c133e1d9f05cf854043e0221309958c30044b02156106308980269631f7104b8879c43e121f890504482c63ee208930b9682cb44e630a090ee68294a56631db512204ccc63cb60b5b0a6d8256c2eb61cdb0b1382e9c2f8e24409098c224c2ce22231121885acc3d660a5316188266a4463216104858b0c618e60b2b062a490c61802156d0fd08d34418aa0b2b0f95822ac18e609730ab98266c2dd6169b04b6879b43cc217610aa08783c29b634110e6d8217c2f8e3ad18ade872f4153932d18be382a7245a30c0112c082d844c0134d194a885d843c1e0c55059587cac115620e10639825cc2ae6091f04cd85bac2d362b9104b6879b42c9a2f1094a8c224c39f20805050287814145e1e0f042f8315450c208bd110887cac11560bc30639825cc2ae6099b0b7585a6c14a61e6d0b198284a57230c010f3085d842a821e0f062a8796c16b614db059587cac1156095b0bad8736c18e609730ab98329c174e17c704cd85bac2d3623011f90825b43cda2f119a088217a6e230a530a9982a92762314db1b808796c16b6095b0bad8329c174e3f209c88c74b42a5a1f71044985734139a361185048294c2e160b730bcd4c84618e622118e7982cac47412c118fe8852e2682308930efc8a184117a0a131008c734c7fc3163305294bf8641c23be09bf0c534c2bf927e184ad8589a77c315a1062a4af862c4e092704ad85d6c2b8e15a70b538f08273c3092d041a4a7863cb60b5b0a6d8256c2eb61cdb065382e9c2f8e3c209970c796c16b614db04ad85d6c39b60ca705d385f1c7d4120e18fb88224c16561f2b0639825cc1216099b0b758858412da1e6d12b0c7b342d9a2961850487cb414a521618fb88232429920a089b30c2cb414a5266185d88542274c30acd04b6823544c820aea9e30c294c58c30c7304cd4d18619260b33045987c3250c31df9045e821542c262fa184558de862ae6169a93d0c29ac7743167305754ae862e561673053548e8618aa0855045e85e826b430c010478858c418622e2098d0c98842a1121a18bad824ea7d43156d1a508324a6d43095b0ad349a86178a16ad0ba44aa86155a17489950c55b43e261713045188b0269431f130b898538c15c61f53059182a727e43156d064987c4c2e26172304518cc865a821f529190c79842a813d2196108324a5a43166105b0855024a43156d0f8985c4c11462f409090c2a947c4308c505044b8862a1215411310c24ec7443175b05ad4a88611e20ac90f6485422784334c106494b0862c4e092704ad85d6c2b4e16a71010c7c4c2e26172319604df06192615c705e38256c2eb61627065382e9c3c861f130b8985c8c718131c186498589c124e095b0bad8571c2b4e16a71ba04cb0629c61f529160c2b8c15393cc18ffe82a7259830819046c4d3062e2628c11c60c2ccc3ea528c18ab687c4c2e260b2317a0c28f4153937418f8989d0656823b418ee987d4a5683156d0f8985c4c2aba2d41847182a726a8308930f358266c141a31418a968294a42830a450fa94f9062ce60a6b0fba4d90618e61cea9320c59cc2b553a418f4182a725483095b0fed4c9062ada0c930ffe8300c750134418e968282248830b4310208750a50831db10a844c106186215089020c7a0c2ada0c93054e85ff413061f5295c0c260c18061f5291c0c7a141252171896c0c28442a1135818f6c8ca024b03156d0ede82af4153931818ab68324c16861d4304018280c75030a9d0b4187d4a65030b4505d482162790308010fb887ffc2bde099f059f89c02610308010fb882e7c117e27009b80c736c2f8d27018ac0828243ce6330184b98742a46030c930ed985ecc3ea5350184788324c2c8a1e450b52854243ea616910ac1873624c0315410be38736c29b532018fb88224c10e61e730639825cc13961d0b0fc287a4c1411) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28958ecc831442af61d5b0f6d4bc5639d631f9138ac31cc13d53b158fb8820246b8933158b1c85ce2462b0971148c879c25a2b08010b60820524a2b0ab50a8a87952522b08150b2a4c45610020ac10b6085ba46c2b1655130ac592c16e60caa950ac30042ef21f790b628b0562d4209689a0ac7ba4482b0c730fc54e056188a15310fdc4c0561926230113944ff9610020c0b04c587e2c12e21ee90b7482b0413b20aa896f2cd2c43cd935e5844982b3412da1ceb0b75831cc12e6099b054d89b96142616131572c218c65cb1dc3052948b96460224409e72c55b419260b7d0bbe8250a71cb17610f874a3963ffe28651c3c8795412aa1e150eee827743bca0a13143c82a6c2d360a510feb825cc2ae61db50b758292c3cda1e2d175287ba43db209970ec182644116a0a471232c756c2ab631589432c7494104a16250efc827e4614a096d0f3682b342b9a09cd1b528795413ba2ea5197c831cc1636089b0e918204a5d4b1761064b4da9611260b2b0b95822ac18e616730ab98266c2e36169b05298748c4e0930a5840087dc411261ceb057585bac18e6167304b9827cc3c96174b0555827ac2de6158b0ea5856ac2e361f2b054d8c7e43caa09550f0082c0439e21ef10eee827742dba151504f2832a410260b550f888748c2cb209cd0a6987fa415aa151905f04d71610021f710fff83204150214e10e7082b842dc21f6704f38779c182e16170f0b8545c3a0209f11c7c830e417ea31450f36873ac2dd60c7304b9827ac3e560a9b12dc87fb4127a1e5504ee8d7e4142531458f168e114117a25f89722c300412c22b889322c796c16b614db04ad85d6c39b6162705d385f1c6301384584498ec14630a25b90f2a87fb413d615eb0ef5831cc2ce609730e75874ac3b36096d044a8a616139a366098c2c224c1656172b0f95822ac18e6167304b9855cc13d6099b0ad585bac2d361fed04b685794139a1cd50529856744e0b163304094ec163eba23051afc8e1e2460b156d04498324c3caa1e150eee827742dba15150eda8d7e41426089b063985d2c3ed608ad0619854cc3cb21ce70ec182644116a2ca906238291c153a095b0ead8589c3b4e23010fa985ff42a8535f98efc897e62ec208e69cfcc5734139a32f898fcc200439d616eb0639825cc10e61f2b1ddc4abe63e2a1580997cc7dc41126090b04cd8a58269f31f7b127cc756c2ab538f984008220419020a810ff38f9e45af225b90ff68a6e4127a09e504aa4f5e6162a1e5496bcc224c13d61deb0639825cc39d61d9b113c4f9e611260b2b0f95831cc12e6099b0b75889e612da1e6d163cc27346281347984b68e4443cd9387992ec8224a50f308010f8a827742b022fb985098dee610e60c73044d4eee64b721fed049e88ee63caa09550f8a8d6e63bca158092dcc5794167a095494dcc7fb4127a0b150b318795416561f2b0639825cc5e9216eb04e6825b2597315e511ec4d2e654421564925cc2004159a09e51d30825b43eca0b550e7589ce618e60aaa9d9cc55b41926155d0ee98768a7a7315a70fd38256c39b61fdb0e9d8c4e654421770909cc7dc4112609eb0ef5831cc12e61ceb0e858766c7873096d0f3685734139a29609c1cc73ac2dd60c7304b9827ac15361fed049e8798c14252bd9846d87bea67b316730e9548f66112609b3059e825544bb30b2b0f95822ac18e609730ab98266c2dd6169b04b6879b4142609cd1ff04f3663bb60c50966cce2642ff534d9840087c9442c2090b0e85831cc12e61f8b0f39877ac64b215810ff6821a454b13d5984cd8f9643b3535598656872ca4ab30b55046a4e56618021d6117b44c56618021fa111904f96618e609730fc5877ac64b21fec952cc74f43dd132598f9e8d46244b3175b05634f1663c0a1f12962cc324c3c0a3740922cc23c419260a030fa9877142aca1645064c854242b2214d895ccc99a42c4d339985ad88e665f9223009eccc329c174e17c7174c4966610021f7104b8879c415a21ed1170c4ba662c0a30709b4cc208c155126998ae382f1c12b6175b065382e9c40d12c999db88781465c124998f9087ba27133095b06534a26610d21580984cc5ab42b0620f09f8cc27ac18e60c1a9b8cc7a142a31271985048294c3f0a33198e6282a924633085d04f44f4662f0a0a08968ccc9a43f1535198b94827a24a3309cd1a9482822523308010fb885b4439a22e198ac082cc4141126199e34827a274331e3b0a9d8756c11b61f7b0f3d8b30268333d690fa9490662f721fb905fc824e2603321a10a8448066100217c91ef44bfa62ada16f50f7a8557412620ba299f4c2f0c2b0a15d29ef4c2004179214e90e9b497a611e208050498855942ee20c4513304bba63b061eb504a149ba63ea60a9d1fc482e9a65d33f290eea48ba612b61e5a9e74c299c3bea175b0ba3493a62b82177105508550261d315650a938236c2e0d2f698530855026ed30c031fe449da639b61fa69db4c236c3f0d2b698fe68562266d308190fac48da62b8a15089eb4c54243f4e1cdb0e9d495a63c863969850187d4a52d30afb0bfd878e43af13e6985318294a5cd3095b0f2d855024cd3095b0bbd4e9a63ab61ffa9534c256c2ff5326986398242a44d30a690f744f1a67d52173d0ff64d1a63dfa0b85058c4e1a618020821061087ee240d30c930f8985c4c3e4632c093d4c54bc1252164e95d4ca4a4169d33a98517824a4109d3da98449879f42afa08d504af4e6a66d520c9294d4c20642eb131a98416854224353099b05294faa613d21cdd0a744daa6166608b30b864eaa63b3624709554c5744151132a98656874d24553095b0ae34f2a66d4223009654c771c178e1d5b0bad8291c130e17550b9a4fca616862f2985c38756c3c4d27298fa98260c2a852b299b508329a66530c7304cd891c27a530a0304194b4a62c9235298e628294a4a53088f049482cba5253168f0494822ba425308f10f24825242ac936298ab68324c114617231d404c8a611e2168904c48559258530c930f8985c4c4a421723059982f1c7f93) (ReplayFast.packedGroup 6 0xa090ec48f0f24dfb3b0d049d4ebf610021ecd147e8560471fa1ee915be893f648ca15669c7ec76a441f928fd8a94827847cf920fd8bd48273c1322158313bec736469f2315895bec312c149609730ab985bac2d360a6d0509878b43f46217d84c1872ca7cfb09e90e8c8d9f673e2084a933ec20043f16154b041582cac39d6089b04f487ba4142616130f14854a43b521fa304e18a7742b020a730f39859cc12e6178b0fa58742c637939bd84ad8569c566131bd8fb8830e4617a2f3d0ea285a94154a1d85050487624517a095b04fd87ee4717b1fa11ad04a2f63cb63158985ec7e8469b920bd856685ad412d92f3d8fb8823c44fba09cf05d485ebc707a0a590fe28231416320a090f70874241112096d0a5a85724587a095b0b6d8c8f618a21e911e1ecc68462b12c3d8478858ec50823b749c1ec7e64154a1685101ec57247fbb156517eec541c6fbb22e918ac49f7617321669043c82a942d0a1d830ae48f3742aca095b0a834a77610021f210bd4821a4139e17af0eec85b142caa09e515ae8257a79bb0c7b0bbd8cda269bb0c010fd288c042b4e0ba704ad85d6c13f60b5b0fdc858c42a812b5d847887954296a09910ae48760c54aa20351d0c823e42c2228409f2ec20043ee208931b76827a43dd215290ed48ca7418e6082b0e758226c6bea0a130b0987fb43b8615eb0ef585fac2ce6097305b985a2c3a161d9b0eb98294c2b021e330b1982c842a420aa505368592419120a08994ec2004180208930fff821cc3cd61f6b04f5856045b6a1fed051087c84164217a9043487d0c118614c30b1b827dc3fde1dbf0ac987efc6bea0bcf0437824341536169b0eec85b1412e615730b75822ac7bda0b5f0f2a852d43b0609910ae487364406a1f7b06088756c2ab615409ef6c7dc4159a096d05368db34396a14f10456487b62eea14f50f6685f426ddb1f8b0525831cc2ae609eb0b4d8d7d43fd92ced8be1874a449db16131246827a251db0b8505294c3b658da08009076c5fac2b020b730eb94ddb67d5a0c7304398242c4b32160b0f05855cc16e60a4b0f4d886b252db1f710449855343a9a286d055f4d9b63f160a4b0639855cc10e6090b0b058966258db09e90f74854a470db0a690ac04a1b64d5a0a6d0b75825cc18960a9b10d649eb613ba16549dd6c2bbc17de31f10415828ac5b5b0c7304b9827ac18960a9b18d6c7fb4435b36ad0f744fab611363fe51b56c5774142526ad8fb88224c2a9a1d4d0f1f87cfc595b0a6d0ff6892b64e2a1cea9c56cf4b418e60c0b044d8d7d43fda1deb0bf5825cc16e61d0b0eb9896627a5b08730485827ac4b321fed0f058d7d416e61e9a9f16c9bd42ad92e2d997c829b26c5b15811bdc8584a745b08010ef68245c169e35f50a948d3241135242d9b208e0b61126099b052d874cc14a53fcd8478826b413aa1dd50f44828b2579b09730f394cf36298a0a5291e6c7dc4112617050a8c85e3a4b9b152d1bd84e73619461db894e6c760c11b131cd8f4185b8c2c793ecd8a96829b25d9b09c50fa94db3611360c9b0639859cc3f5617f305358afd42fa208f49266c760c29b138cd8ab68324c15861ec30edc4fd36180216270f138256c3ab61e5b0abd8b5d42a813d4d8600855b415ca1f9f15868cba479521d8690a6c30b42b113e4d84638736c17f5364d84ad8796c76e13a4d8ab68324c13061e8313744f13611e20c930f8282a1416de16030f0885ed47f1b159916fa82d0a6f1b157b1f6a49e3619261f5310068319c3d6a1d5b0f1382d0a6b1b08f10649878442f6a0b430b138789c12b61d5b0b1d82e1c47aa174d0a6682f52791b0ba10ac04b2363d8a15089a46c584c491b37a105254e23618a21d270e6d8776a411b0c190b4c4fc36296a1e830ea14dc3613220c189386c2e9c761b3a2118ac4ac361802156d0a7282b943ba92d0d85e6825b26a1b17b50f0883144128615990eac830627c1b17b50f0882f526c1b1e110acc498363d3215590ab24a83618320b5b0bad859ea781b093915ec87d6a681b095b0f2d8e562701b17cd04d18f3a46be1200d8be68d7c27feb17c70e6d8536c5c8927f584ad8efd63cb62e4495fac224c29860c7491fac5cb43a5a089496facf9c43c4d35f5844987d0c11860c1294fac7b342d9a32f890fac7b3468813ef58af2825525deb08ab0ab98582a4deb28f5054e4ebd645ea1e5512da8255245eb0b2b0f95831cc12e6090b0b758f0d251eb15c705e38256c2eb6162705d388c042a853b75857d85fec11f214f905fc878e25aeb16a90488876624aeb08010fb887fb413d615eb0ef585fac18e6167304b982dcc18161e2b0595874ac3a161d7304b8879c44b3232350b5a82ad45a2a16550b9085604112a14d10f98828225b6b169f0bcf87fb24b6b080104b8879c42d8217210ac04fad62ada16270f138256c3ab60afb0ae3857ec153a1ea90ad189062496b096511ea858ec1276095b0bad8589c178e23350bda8580c3b061542919ac55b42abe1e1f0baf82a743b6a1d8304018550a426b1e110b01876625c6b1e110b018a2524c6b08f10b1d88da4586932358605873ac786b2de504b64b0d618021e5b063d85dec2a82081912e4480d63b060991062885b6c4fab095b1deac31ec2ef608190a6c48f5611e216c904e4854226bab163b0a9d8256c11b6097b0f3d8fb5618321598976ac5344141136d58f48854224dab08010b5a88ee255ab16db0aed8256c11b615a70b838f25249ab0c010ab68311c2b8e0a9d0e7282b943b6a0b3493aac20042b021f150f2a859542d6a081496aacb054180135558ab6829f4153a22a904134c5563b6a09910ec18550c57321cd8932ac31ec2ef629a8952ac7fec100e1d5b0bad829ec11f629a8922ac2bec2ff628558f1c82de260ab08f10b22854242d2217590e6c87c6411320843174a48e5613b209291f544b656183209989acac26142b9a15e105444a6562a121f530a7185ab439652e958478831442d2215090b228559412b216989e4ac8c042ac92c958edd85fec12d208f89c4ac256c2db5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x823051789dac7436289b0ea287f147cb60a6d0e7585bac18e6097304cd82a6c14a6215b8f198284a7cb71f710449854cc14a6099b0acd85e6c18e6167305b987e2c2a960c6b0e758226c2f16170b04f487ba43eea096d0509828243c521da9043c82344161214b50fd1874243d5e1669161e82fe42f32095b058c827ec2c4e14fd0fdc830e44e1a0a45180a4a26e1126391b05368cc6c1426163305298cfc47992099a998dc226c15360c7304b98cbe4145625f09c8dc7dc439d61eeb063982dcc1216162b130dc97c414113a1b8fb88224c29e230eb1e75831cc1716174b04cd8cbe414a60a6d057585bac3dd6167304b982dcc2fe60a6b05058312c1536162b0fba827a43dd20a13055285f4414660a630b0c879c42cd20b89052c4f3ae17e60c6b0e7587dd414da33710be84c3ae3ee2089305248731466920a6c93b5c224c399a0acd0b0f8d5ac14a62a6b04cd4d5ae11260c3319d58284c3c660a630f5782fe474d6361504f44e9ae3c52226a9535c31cc165616549135ce1ac154a0a2b04b987cac2ca9386b8b428324c517a30bd13868256c3ea608670601820ca5757161319d5c5a6c2ae608ab0b2a4b6ae10021f71044987ffc4e9629c311ca827a43dd236c30f14854a43b521ddd0aee831a43dba1fa905348538415c20b670fb38279c3bce0c170b0b8545c15e209f10b7382b9c14261ce705fc8226c19360a9b0b4d87a6c3bb216c50639859cc12e6157305b987fcc1796099b052d8752c2c360a2b0b75822ac3c162ecb12e582a4c5b960acd04fe8f02c16312dcb8536854b4439525cb84498294c158a0b8505524872e2b621e711b664bb2e112609c30ee18294c6e960a6d0a9982a942d0a1d8304c88e86479ba2a2104ad8c2f42a0e15649ba5c25d42ca9274b840087dc4112636ed0ff6827a43dd209eb0af5877ac12520c730b39825cc1816089b0bc587d2c3b360a130b098908c3b861d750529825c43c660a3305318f97439c20ae10e80829642cd12b8b8ef682fb4122e0c370e768dbb4715a09e904948f972631728d31b458245c186e2e529b45c20043ee20893120587a042ca209510aa8878046d66089b064d85a6c18e616730ab9827ac13360a5b0ac585b2c14d60a4b0455827a43dd22eb30a7a823d410ba16cd0ff682aa414a61ddd0aee87b7411723c0b8f2a87f142b5a1d329205c20043ee208931d5982a042c021d010578827c46d66089b064d82a6c2d361e9b0639859cc12e6157305b982e2c29960bcb0fd5827ac13360a5b0bf98562c2d9615cb0535828ac2dd60a4b04558782c13d21ee917598b1cc2d9a0a531339875b43bba15dd063487b741552163910d1874cc3f8a08b90aba859524ce71fed0b9487e14154a14c50fa2859a258e70a6d13d987fb42e52085d0e7a85dd42fa20c750ffa879c24f6708930eb6831a43f520aa918d9854cc2a5a0aa51538874e411e931b384498294c158a38c89759c5f0c6d3136b38b0985f0c44253ab39e498e2cc18e61f8b044d87ba4142615dd1e914e2ce11260873048587eac13d6099b1be98cccc2c2624d319724ccce10020c9b054d85a6c2ce609730ab9829ac2dd60a4b0455829b413d21ee91a198560414d21f210ff6821742ca9343384008224c15821ec10fba873d418ea1dc318a04df4e10021f71044987b342d9a0a0905298731449a60c9b054d85a6c2ce609730ab98572c14560a4b0552827a43dd21f850b948b34e1652386d0ff64934e142608631e914a34e112616f7100c87e2c10960c4b0525831cc2ce609730ab98266c2b960a2b0b7585a6c142616130ee18208c75c52e5384008f24c69c61ced14e1827a43dd215dd053487b741426089b064d82a6c18e6167304b9821cc12161fab04cd829ac2dd61581056087b045d260a6d0fba873d418ea1dc312e64ba4e3ee21ecd0b668a7d4141237b11149c731470593c93840087dc411260b6504728767c2a021f6d11098226c19360a9b0b4d831cc2ce609730ab98242c1336158b0535828ac149609e905548208c29ea17750f84874e42d9a2c229109c224c142616130ee18208c5bc60aa904f487e2c10960c4b0639859cc12e6099b0ae5828ac2dd63ae296f1c224c1316158b0ec5831cc2ce6097304cd830ac15d61dcb1d71c294c3c6616330552829b43d9a1f849a71c200472c63d23044d85a6c18e615730439827ac149608ab0ff6827a43dd23d63842e87ca46ac7165512b1c7c842b013963840087dc411261f430a618730c2eda35f51b768226c19360a9b0b4d827a43dd20c730b39825cc2ae60873048582a2c2b1616cb0535828ac2dd608ab145187b3414123ea30ac089a8c3e4221a38ad6879527d470801056087b0429e926a3840082aa42b0215210f9082c842caa16490aba87f14117128a3840087dc414da08f50bba85b0415521dd10e9c8282414920aa49e91c7dc411261613121185f0c3b8608230f6687fb413d61deb0639825cc1396082b0e858766c4e312c2385048cc6414a5242384498284c2c2617c30ee187fb413d61deb0639825cc39d61d9b1ff0829b27b870a191861853b439da36c314e1c292c558615730ee185a6c2c2536c38f748c3b42bba2fb89561c224c3f160a4b0639855cc1336169b05298218c142530c3844987ffc7cba1eed0b3e879f412fa157d0ebe82f5c11ee1eef0b4f854fc3d7e15bf0597820144cfa0c7304398242c1516174b0a6587b2c2a560a39061c8fe0c296a30429421c74543ca930438bda8ee0c12bd3f838ae489c3446022b8293c1c5ad4770709e51d304ae0e5bfa1d4512818a60c2f52086904e785b142f5d2983840087dc42b0215290bf28a3f413d20a0904258292c2c9616730ab982dcc3a96169b0655874641426165504aa87b84156a08950406830342c921d111681c31446a073895145e4940e10021f710f748316418960a4b0b258273c12e6157305b985b14145616eb0b4d832ac2f5e0aa50509831e43b0a09630504852c43f1215810f3685f9447fb0ab5044a859525bfb1f7104788324c7fba0c45052287d4c75fa) (ReplayFast.packedGroup 6 0x213904b9820543b36256095a7c7cb41411334f84008242c3a160c7304b987e2c16561e730ef585604572e09550f2a87c543e42300e9527c2004691e350f11c78a13c4b1e090b1fc78742a509f080104cd8766c7f1f0c7304b982cac3ce61deb0ac08ae5c5085238f9f478963c1336368f0ecd4963e48e2096d1238882c43cd9218f95cb89d5a7d1f090b0e858da3e18e609730595877ac572e0955128a8b23e3fca1fec9a47c200439d616eb0639825cc10e609eb0f958ae5c12aa1e55128a87454461f1fed0ff2856025a1f1e0519ab4d43e3ee208930aa68753418d9310f8f60825cc3e5609549707c200429821cc104f48985412a9320f845c82aa2441f1f710449855343a9a1e3f0636892b4572d300f8ff68217415d13ff7977b8a7dc183e1fb3061c8afde3d6a33f7937b8c56247ef15290a8c4f7de2c9a24671f8b8750c772e2c7094fbc26cc62120aa51f7bcb32413d52ef79aeb8abdc41ed26f78a6d8dc045d2d2af784d982a9410560a2b0639825cc13d60c4b054d8d35c4c3120f784008307c3f661e05146b892dc736e2f37061c899dc3f16164b063982dcc13d60cab0ff68795412aa1f1512db499de100209e90f7488edc16560c7304f587fb4550e1fa90534831a42f1e08cf0ac085abc165216c5041782114407923b784008795412aa1f2112dbc5f942b0139b78439875cc18e60b730fc582cac2fd61ee90ff687ea43bba08cf0f2a87764296a2736925bc2f94566e164b05b9832ac12aa2f378a5a8dcde1872273799988c562766f311705a14acde100209e90f748c9643a521f290fce820bc2f1e08450bec8580c2ce234370639821cc2b020a210bd48fd345dd208ce9a1bc2fcc10560c6b19eb85f44154a1dad0e7a4bf5e10021f210590859545dea1e7099ebc7e2c16563dd784f48217412a935d78546830e4171a158d060f87ecc3c0a176f0f46823bc4e123d2119508329c12b615a71ea44d35e775a24d78fce8584a71af2b9704aa4a35e66ae176e986bc5e347a42270919508e6f4194d2757928a87fb276af0b550a6a4ad5e3f3a09e899abc593446af3b1118ac4f55e11e21ee30438831342e260ca70b538269c12b6175b0e6d858ec160e0a3b151085dc42aca0c3116464d15e2c760a3b189c4e15e2c8a208c942bc2b342ee9305797cb87fb43e7a3ef497cbc74f47af137978f74898543ca93b9795948b0a2572f1f3d0e9e87fb2472f15230e7a4f65e2f52158096cbc2b34692d3597864987c8c3c261f530b41858f2432f150905e287d4a5d2f1e5b05ad8256c2eb6162705d38b1c2452f15c704ad8589c712d34978e5a824b418d938978ea18f19c168530978ea18ae0416853f179d0b8324a5e2f391705a18589c124e2be104ad85d6c51ea15a70b538ff9a4a2f0b5d0ad44e45e63821ffd188bc300c749a1d429f0bc5ddc2dee3649100c4985e18e61eca9d0bc571c178e095b0bad8589c194e0ba7120bc750c16861f130b898774c71813fe78ab68324c3e261713065187c8c664133e7840087ba413d208690594856024bcf1d43193382d0a53cf0c9304d68919c3a860b4316148329c154e095b0ead8571c2b4e0b4704e38b1c46c5209f50be9858b241cf1d5d04d44fd9e10021f71118a879c412e20aaf05fc829bc11621731176a856024acf38990f2d4e59e2f8e1cdb0a6d8edc242cf15c704ad8541c6ccf15c90ab24999e174e175b05ad8fdc264cf0a0304018e93278cf0c030ffe8e93268cf0ba9062c4919e63822a0915f08a3d260cf156d0ad382e9c12b6175b0b1382f1c79820b4299d3c20043ee214e1057082c626b4f089306158326c42b60aa498d3c266c3b360c7304b987e2c3bd63ac70f74827a439ce1fa91b784b29e3a5209e89a53c20043ee208930a7082b8439ce24270f74827a43f521d290ff6827ac18e6154b044d8cf1a6a4f08930e698570c59592927844987e2c14960c730ab9827ac1336169b05298584c142615c30b3187fb2684f1d230b094909e11261f8b04258292c18e616730ab98266c3a96169b05298cf1e163214d30b094f71e13d21d2918e34d71e14da0a130f1687e8c396531c78400827a43dd215290fd485ea45e8d3ac78f398312c3bd609e91e63c74a4550d2cc78ef08d1a2698f080104f487ba42a521d290634821a45e8f20ed0ff64dd1e2b061f5893a3c20043ee209f10a788891c170a0aa51de4820ac14560c7304b9827ac18961f2b04f4874a4550e2a4785b285d942ca9224793c382a9418560a2b0b39825cc2e360c4b054d827a42c26092912c349e1e3d0a3987063987e2c1636089b04f48584c4b0f1d290e914e61e112609eb04cd8cbe414a60a6d0f368ca1c660e0c9a9543cc3b43fd9328784008284c2c2608631b8382d942eca1f6d0e9185c6c2ce6172b0b2a4dc1e3fda1d2904f48212c660f167305b585ad417992d078be38736c29b63f709c83c5aec13f609a90fdc4841e100208930fff8c62c14322ced15c588bec17921fc90bb38240440321f8b04258312c14960c730b39825cc2ae6099b0b798752c2c360a2b0b7585a6c142616130ee18294c3c6616330552829b43b0a0acd04fe85f843a3122fb840087dc44bb61e810528877c42e2e0c5704ab85b5c3bae0a370f0082c0439e21ef116ed882ec47760c7304f587fb4538623950f748765c3b5215dd063487ea41426179704cb82a6c17f21dd90b62825cc14560aa50b428760c79ba095b0ae48541c2aca33bb938688c02477708930fc5820ac1656089b0f7482a941426161305c2857743fda24230af5877ac12ea167304b9874ac3b360a530631858cc47fa1e6c905dc224c3f8a213b063987e2c11361ee905098584c2bba1e330ee1894ee3fda0a53149dc77ac12e61d9a909dc224c3ffe1e4b05e5827ac3fda29c30f748577418d21fa9050987fa4158a0c9b0549854cc2ce60a6d0b798752c2c360acd04fe85f8416313ddb8b3088b425bb71ceb16d685baa4bb7080104498b6ac3aca0b650bb2823942bce15570bdb825bc2e3e0a9f05cf854043e020aed15d58270c3b86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5061b2d09d682c0c37da13ad09968413be57a11687829faef43172d044a55e86100208bd0b098dbb41136169b0639855cc10e608ab1d9785602fb4379a1053f878149b4355a13ad0d7a8416bd55a1a51099686417a27a11c375e686100208bd0b098dbb43dd2169b0f90855cc11561e54af50c30e4dd4317b519fb53a86136615250b92829fc18726821040087814ae420a010ef2992842b9a15e125108e1bc2ba2166b154482a22c9434a210fb882b3470de0c6b0535831cc2ce6090b0a9585cac15d60a09062a88fd418d957218400978845a1e09df04f282b3470de0c6b0535859ac18e6167304b9821cc1556084b0b9587bcc3b561581062a874543e420b550a748535411aa1e1905f05788610021f710a7885734c8420c73043987dac2b0272212510ccd5c13bd722184f285dd414d616730b9582bac18aa0c6d0b8a874541159642186358b43c13be09e50bba5a08657ee0b5ea410c2c442cb1702184788324c3b6a097f1e378a93c4cde216f2e6087c14110a1657061c92f04d7831725336052f0610027cc1050f877e4117a210717b788f7c789a27df0fc78560483820b2b0655831cc16e609eb0b258f31c4c3141c184008795412aa1f21162f87ba4482a09eab360c28942a4a24711b248266c3b360c7304b982cac3bd6221ebe60c781440795cc19d1f91a0439f217250b1287be4187248c0bc60c8384f08247413ea05230611e20c93202088384f08247413ea0931042e9a14cd0f2f8b7fc3c9d47418400828042fca0955062a874f4572e6341844a8cf642bd57d4184008cd3c9482158138a0831cc13d62b970f2a825543e2a0be50ff65c5063ffe0af30fc58552c3c561ceb050d825b46d9e16cd0f6687cf411d209fd0bf085c62948308730f39831cc12e61ceb3e20c766cb883096d1f67879b298835501139b85d5c39ae36af05cb5e106af022f9719a79e604572e1fed05f28255280837e812a8093e0411ae2736a7c0cf7dc2eae2d0eabc0d4e0412161d0b0639825cc16561deb15cb99602a703798115cb9960416561f2b0639825cceb03099b0b7598602cb032f97164782552f30309eb0ef5831cc12e61ceb28c0c766cc303096d3c80879b2fd0309d70e6f874bc2c9a0aa318ac8959c78b146818400823c419261fff17b788f7ce2020a011df7831cc3f16154b0595875ac1436221f0af5877ac2ce609730e958742c3b36247104b6879b4399a3ecf061c9e404ea0214cd0f2f910045bfe3ea904f48793c112a1f3d062a8730471e209fd15df82f32ea032dbf2a80c5f5c79ca45019bee8589af2031f710449854b43a5a2730b880c2004669e15811cff87cf4572e09eb0ef5831cc12e61f8b0f1582cac3b36247104b6879b4399a1e2d1f678205418aa1e150f90853a418723dbf2200c23c4192608cd0a668797c39be1e050b268b7fc3c9e09290e9782a8c12622bff8f89827d4154e1d5b05a34b7fe2c060b4317948f83273ff0b7f11d7825cc12960b4b0b558766c16aa247104b6879b43c5a3ecf1b3f82cac19560c7305b9827ac2c961ee904f4829a42f521fed0e94830e472fe09d70f2f8793c5cfe1ece9cbfcb6fc2fae155f0aa78573c5cff099110374d9fe10021e5504aa878543e2a17150f9087ba43f160c730fd5827ac10ea1fed042e85e743b3a3abf061c8f6fa577f1f710444832242e313dbf9cdf8b6fe6d7e08d713d785d5a737f156d064985df43efa3ce515b8874d26d7f33f716878297a757f08f1064982334299a1e5f0e6f85f7c2afe1e7f0fc6823fc3afe14ff0e7f82bfc2dfe1eff04ff857fc3bfe0bff0bbf85ffc2c061f7f0f2782a8c3a5e214918e48dc64168a1fe89d1fc200449be09d70b5f826cc3bf208bd1083830e45ede096d0f3688f7c5fbf27df18ef856024fbf3bef063987e2c16563b2e91efc21cc3ae60c7305b987e2c165617eb110f4c77e100223af04b98766c79be2e9f162f8795413d61f211a0a4f37e12aa3c9f138a82caa49bf20df0efc854dc2f7e3736906fc20045ede381f19a78e47c18e6087304f58266c2b022b971238825b43cda29f5061c8be7c58be09550455832ac2ae60b730b4d8592c49323410962fc20045d3e1e550f8a87c843fda1ee90bce8d2325f3f15370bdf82004793e2e9f0f2a87c543e421fed0f7485e74149615730b4d8584c67ee1f5e974fc5cac1956167305b9824ac2c962319040a4f27e100209550455832ac2ae60b730b4d8592c3dd209e90f90829a42f5234110ff687f3c3ebe1d2904c8881bc3e9d391f840087e2c3c560b2b110f85fac16e61d730ac08db3c117a2fee910fcae5c67ae1ee90f2a8907e3bba1fec9c0fcefbc18e61f8b05958ecbc5fdf15370faf85efc675d3bef840087dc41126090b04f58266c572e247104b6879b475de0a090ee68322414a6153312774ebbe10021f710449853c4149232f904e9893be154a364905158c43c13d120ef8fb8831243e212f6f8400873ac2dd60c7304b9821cc13d60c4b0f958ae5c12aa23af04f487b042b01216f84a687b5c39de093f1b9b499be6a5e220f1a87873ac4e2a322e9e37c59f417ae1eef0a9f8dcda70df09e5142b4a1be125237189837c5d543e69206f8b01878446b1a388d05a149ebe3c0a3df69dd7c5dec39b12baf8bfa87dd2675f0c3919fb48ebe10020c4b0f9587ba43e421e549cd7c55d4102929af8601830b42fa921af863d855ec5b292eaf863d8de326d5f0c4d178b49abe2c4e092704ad85d6c2b4e16a71657c31347d4134af84008242c3a160c7304b987e2c16561e730f7489cbe4ac61e549d97c20043bf208bd04aa87b0413d12d2f85a28d19a6a5f29cf15cb8c8bc7c5e090b13178cd3a7c5f35cf10178266c4c5f1de5063982cac12a9322f8e7585bac18e60973043987cac705f26d504aa857943fd9202f84008d73c13361d9b0639825cc3f161e2b0595879cc6d9e15809ae7c7dc4112624711e1c4a73e3bd6213910e7c25cc75513ecf8fb889584112536cf840087dc4112609550f2a87c543e421ee9057485c9410ba1e6d04b687fb43bd6) (ReplayFast.packedGroup 6 0x894bd64c200411260a013cf887ba43f16084b06258292c18e6167304b9855cc10e608f304f987fcc12160a8b0f2585d2c29961ecb0fd5879ac3ed61f1b04cd85fcc3a9616cb053582dac3fd6085b051585bac2c167a49332482f942caa15c90b9085c543a422a713f24829b42eea4049061182abc14a60805256895a22fc931f710449856b43d9a16cd169482822cc931ddf043a9f122f4931e290e9485ca43e9e0aaf0422884d4849337dd04bd5f126bb123f670bfc8201414de0aaf202492124144615850ee68b04290930893052982f343e8a5788a024c224c14da678905298cbe42a66578984c282a92cf131f71044982a4c1446158505528574c14921d9d04569f6262e2a1654aec4c20043ee208932d84859542e4217150e90857244e1a4ad13e44829b4ad120a53045682924154a0ad30f6983172ad1308930b19824cc2a660aa50b2c859e42d0a1fcf053785b147fb97c898fb88224c19266709052982f3418660c89044487c243ea60aa50ea287d14298a3fdd0b1c87fa43c8a0a450b9c824643b1d670984498734c2da60c5cad84c7dc411261ee504ca85e743b3a6ff12304856b4141a690904e987734154a0a09042485e24114169098fb88224c14a60bcd0a78832243e120aa504b887d14298a1eb10648822828c131f7104498324c14da400905048e9c414a635410619854cc2c7e0aa50b4287614130a1f4f055789c3412621f8d0b0192b44701a1f52a004c7dc418921f8904505bfc63ee2089325f8856b42c660a5305b18574c3a5a3d18a5f8c224c14da6df1054982d8c2ec60ab10b065b7c63ee20893052982f343c660c8905525e7c63b5217a9043487f3c14de1d8304c885b144ef97ef18400822f4420e4b713b78d6dc4b9e209e90f7487e743e521613044d85a6c18e615730439822ac6ac55cf18fb88224c3f16084b06258292c18e6167304b9855cc13360b6b051585bac2d36161305098570c14a616330f19829b4154a0c8905e656dc610ba179d127652dc65bb67a710f74979c4eae20a69205887fb44e2a1e2abab8c2004a0e215810439875cc18e60b730f158226c2fd60815050989eb43fd95e718595822ac18e6157304f585a6c8ce336ad0ff65e9c63ee208930fc58312c149636ed0639825cc2ae62ac30fb5828ac2d360a930b098a49cf0e30ad30e6982a9414da70718524822b2a0e377b104f48292c6dda15730aee93ec62d360a12bbd8c200416521ec10b2a877743fda09eb0af5831cc2ce60b1b044d874ac2c260a13044a8748c101a3526b2d8c200411261fff0ba1858dc3fde14bf0edf85db439da1593053f82d7c6dda08bd1afa8841c187209e90f748226c1936169b0f14831cc2ce6157304398792c2e96091b0495822ac110615c9205885604165208af04028ceecde6140b18400828043e422914b798c20042b023a2d0a9482ca42fd208af04228ff745c6a1d450e888264414b20bcebe98c224c96a20ab30fd9984c43bda0bed0fa182e4c186e176d0e76829fc3bf27860b098dd8c42cfa0bd70f77854fc2b7e33babb18df344d5a272310aab825bc2e3e0a9f05cf8ceeae4637c31056b825dc5ede350ebe18c2004a8620b170480823b4b1c15431840087dc447be5bd10f00873c4126e08bd10839a64487220b2b0455832ac18e6157305b9827ac2d36164b18d656f463ee2089317b7825b43cda4ad1045e8841c93a233d723489a64418e6097306448773413360a2b1b8852746100208bd108389f7c872215810595832ac18e60b7304f58592c44d21fecbd68c287c2a6e62d0b568c77e495a30a1f0a9b85afcc5a317bf0b3f8ceeaf9a364d10efc82afc10be09370efb8d4bac9a30801306882d942eca0b1f042f83154117a3878b068d7d4415ae0977133757d4610027b5133a882c5c120258e0b3a8cd4bc80a20936bda8c23b4597209371a9752d4610021f71304885a043d020a510b28855442fe20c570b6b8575c3bae0c37051b9af04c72256510fab9b944b4a22cb91687824dadca31cf90efc9a244126d5651905e82b3413ca3e4105755694680a209370f0293144572e09eb16bc831cc29ae1ceb2c2853146e0a21f2b1f3c825cc29ae16eb2c28c3134417a23570fab5c14612aa09e519ab87d5a80a30893045e8b76c12da1e6d04e68a3943fda09eb0ef5831cc12e6089b0ecd8ff8414256391af5082d5a872309550f2a820543c56092b0639859cc13d6084b0ff6877743dd16991a348825cc2dd6096d2d488584c2d3615730525822ac7bad76918fc582cac443d66918b25827a28d230c4b0f958f75ab52308930bce8734c12aa0bcd0b95859cc16d57c918e7582bac2dd60c730b39825cc13d6092b0f958ae5ca6c16891857c87be42f2e52110ecb582461002751105b285d942aae096f058f85c7c193e0a9f0ecf82e7c18aa0b2b0f95831cc12e6090b04cd85bac6b9e5ea10b0f5d4461002636105e487f243e2e09b704bb855dc2eee1f770b7b87bdc120208ed2c7087f8c85c21cf90b928589415f215f90f7c82adcb7c214b6a908c300411e2164d0551824c476221f13065382a9c134e095b0ead8736c2c7615470afd82d1c14762a210bb8876c410e217b10a84829d42a820c451c34857d2b7c31f71061c97a845a1e1fb7063b8279441c220bd05668315439d60aeb0639859cc15561fab0bf98752c2b560a6b0b8d96b848dc265a10e7a831d42fa2091505848ed5a8dc308930a698548ab5c324b90a8c824542e6e167704228f55a85c320190fc58312c18e6097304858266c2dd635cf2f5087edab1c31df704d9877e4117a2107100c87e2c10960c4b0b25831cc2ce6097305b98242c1336092b0b75832ac6b9e5361840a82552c6c3156d06499a9842e860ac30b6182d4c3c6e08bf0adf899bc3b6a0c392b309d9842cfe09b30efc8bdbc47be096d3330879b2ecc31e050e89559866fba0ca6b330c20042cfe08bd10838bf7ad4c30893381087d0c29860b930bc9858dc3fde14bf0edf85db439da1593275096182f0c379a12bd056186c0c21cf90efc9368414fd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb2782cb5543af177058ab682074397a1e831c4b8589c3c4e152704ad8756c11b60c7b0bbd85fec3d76157b0afd85c1c3c0a62050628826442b2e0c192082855942d0a6ff8a082c75142d4a660505cb826e4135216030acc598162a7225490f4b8b52442921f970ed485b8c3ef162058f08876443d2e081904d4980143a8a16a504dc82e5c3d0a092905528d92410564bf904f4580162aca14d90b428565cdff357f90fcb85b8c2ef157f985a282ea4154a36490f74820ac97f3271515cb5cfe63bb640790e6d872f43a4e3896aefcdd6e4caf265f90f2f85d7cd2f165f98ab68324cdaf21743056185b0c3d860c1d048e8254cacc215c90f0282c4cecc21e3d0f3096be28df33dc70f428d922b5f33503145e8256c2d7609fb0a838c5643f420b710eb88556c16b61d5b0bad82eec3ef61ffb0483859ec542a0c6f0ab496de418a21e110ba7826a410320bb914e6832bc5a9217ceadbcc26443d2217cf0be282d14175215650f7485a146c916d79acdc872f43d0645010ea1595e611e20c933cbcc7c14110a7cc0b4bcd1404a2f27179a75c8c562a2f31cbd1f86585e6180208f106498760418220bc10be08770418a209910f4885424535e1f530471951e4396615350f1a858f42baa1e690ffc8c8a2a8f316a50f52827142b121d13049c87f34137217a2a83cc742c7c423648a03cc5b6c3bb6095b0e6d8571c3a4e6138abdcc58ec1276095b0bad8589c178e6138a5dcc7dc411263ac718d3825cc14a61d0b0515853144c3575b98ab68324c16fa177d3cdcd14042a8559b9bd5c8c562d373156d064982b0c2d8661b98aef87814acc2164d05895bae618461774a75cc55b429b633310e6d856f465a17ab98ab68796c29b6095b0e6d8589c2f8e0a9d0ade87ff416856cb984008292c11561ee904f4877743d821654ac5cc7ba413d2085d17eb5c2e610021f710ac0821cc14e61e730639859cc12e60c0b0fc582cac3a561d0b04b8879c413d21f09042e828242caa1f31044a5b4e62ada0c930b6187b0c2f9e0c6f04c885b1462aa1ff905bc8580c54a961398ab68e25c2b7a0a9caf1cc55b4bd424e398e5e856f4ac730a9d331cc5f1c39b614db18ac568e61002089321ec85f242dee09010b80823b42dda3de90efb87e2c10960c4b05258592c117a21070639859cc12e6157305b9854ac1336092b0b7585a6c195608150b098284c2caa089506318203414a61cd3053650f66cb627ef10faf8287c2a6e16bf0bdf859fc18726c693bcc98364f3e262e91a0a855b4112609eb040d8266c3fda1f5d053487c543dd20c4b04b985bac14da42e9256889c348a023555052e8550c602a0b0304698ff8417b944d98449826143ba20aa50a5c854cc2c4637b0b06cd8ba4100215c93e2c856049f3209e90fc58312c18e6097304f985d2c13d6099b0b7587fb414da1f5d107794964c2b14d59844987ffc15261585055285d14168a08ad054182c543ac60bdcb0acc55b411264ad113869140485d23555052e8550c602a0b030ec18234c3f9e21090529549663b521fa906349c162f8b308730eb9831cc16e61f8b0bf587ba43fda1da90fd4831a43eba70598fe7829bc2d8a4ad121748c5543ffa3554a7ccc78a49e3177998ad699fa43c526319317497a644aea1f5d2acc854a49e321f4f0bd288f54496a1e110b018d752ab3308010ac0821cc18e60c0b0fc5878ac165609710f7487774735e1654af4cc20042b924f190ac0821cc14e61e730eb9831cc2ce6097305b987e2c3c560b2b0af98202c2d16096b0e858766c2fd61ee90ff6877743f520c690aee85954112208153f24879d4141a09b0a78cc30043a821529059487d3c155e0845109a8b8d412f60a91173458c6610020a0131749f86418e6087304f587fb414d21ee904258592c2ce60b730495832ac4eaa16cd2e0c5f86610021f8b0f1582cac3dd20a6905908548481621fed0af5877ac2ce609730b458742c3b367e48ae0cc7dc411260873048585d2c13d6099b0ff68294c14d20c330f748212c2c96167305b9824ac195627550f669bba4141167e9840087dc4112652e9050098ba413d21f8b04258592c18e6167305b9821cc1216174b04f58266c12560cab0ff689d5414d21ecd0b668282414a60c333774c7314d5d2156d2568914049f5242e9052e8550ad5d30b030ec1920843f9d52e9be7498ba63c7a42e9a5688cfdaf9d308010fb88224c13d21f8b04258312c2c960c730b39825cc16e6087304858792c13d6099b0fb98752c2d960b6b0b0d85c6c14560cab0ac087fb4e2d21cd304e9877342da60aa50504875142e8a08c5176487fa4155e23f7040287d3c2b927928b8b4c20043ee21fff04fe949a42fca16c105e68248c19122bbf0552852e43e9e15c90ea2914a4155d52698b2a9cea413ba16dd174982f32d8d308930eb685a743e7a7a4904f487e2c2c960c7305b98266c19567ac92d5490ea414a60c3327d4c324c4e1a4ad10fa98300c8a023b370aa187a0c6aa973a98fb887c24111209c0a1d4c234c83521e290e9485ca43e9e0aaf0b0182114426a097b0abd8256c3ab615a70f138c0528353080104f487e2c10960c730b39821cc3fd615810ff299c22b55308010fb8908a4d2520c7304398242c2a5615810f9487f9413d2165504258312c112a167304b98752c2d961feb051585bac14da1d2d050485e14154a15c90ea2974a42b3a0a2305578201495a23fdd042287d3c13c21718ae94c317415fa1f4f229482abc13a214b8a294c2014f253084525688ff72d25308010fc5873ac3f3609e9192c829b43f3a085d0e9487ca4173a16550ac08e9c42ba60a731900859cc3a5a1d2b044a508a61002089337e4831cc3f161ceb04f4829b410ba1f290b2a8560414e61e730b39825cc3a561d9b18a082252df9308010449821cc13361581052987ca43fca09e92f6485952e793089305f2859549b9209e90fc597b2478c14dc9840087e743e5215810439829cc18e616730635873ac3a561775053685fd411295ec98fc58312c18e609730a9585bac7d9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc450522854243ea61e910f5698452a2eb15650edc825e412717e7584789c9d418a20a910f488c5646b420b5b0fdc85d6c188a093b0a845c9d63ee208f10f708584462b21d910aad82d6c3eb61d5b0bad8236c2976093b0f7d854243b120a090ec287b3415120aa50536823443a8a1e2d05dc85d243b620938addac224c3ffe1fed04f5857ac18e616730fc585e2c3dd23dc71a63876a43b9e16690fd7826442d8a7e1905368995412b615070ab285a14154a70150a9982b12ad6b1e1104229c9528d6b08010fff960d43a9e1e112e9a87fb47ab209eb0af5877ac2fd60c730b39825cc16e61f8b0415873ac14361f9b0b458742c3ae61ee904f4877f43c520b290ac085ea43b9e0991062885b6c3db6095b0ead858ec2af65a950b4287662ba6b1fff145e8256c2db6097b0ec383144132231590ee782d6c3f52175b0f74824ec2ada1fff0fc58212c18960c730b39825cc12160a8b04cd8586c10b60a2b0b75877f4b52a168504c2856143b3232f90bae829b4399a17d4ac1ac7dc43d0a3ac70494825cc13d21d0b0f45828ac2dd61d9b0fc58212c6c9270150639859cc141209eb0b6587b343fda44d905365f7562ada1fff0f6f8b43c2c9a08a304ae82c4c3f464b550f9796b543a9e3ac724aa9d55412e60c730a758746c3b361fab0f358206c10ea5cd4ad6ac78446fba4ad58b6d825ec18a2099918ac8264454195cd5864987ffc3d0a3ac7049488e5412e6084b1b24828ac2ce6171b23aa8234c3ea61ce30a7187ebc107e0c69058a935641419475584498294c12461f45176452d56126228bd04ad87f6c13f6177105dc8c5642af23c0cbaaac7e2c3c560b2b0f74827a43bba1529148a525563fda09eb0af5831cc2ce61f8b0f1582cac2f161ee91ee38d31c81621668bd2ac7844108a15991b8683142e4ab1ea90ecc549563c521d98b12ac78f43e7a1d9515cb827ac2bd61deb0639859cc12e60acb0415831ac39d60a1b058d87e6c2d161d0b0ecd857244dfa1fff3b8a8753c3bfa1e110fb8855b411260c930fff959845a1e1e05331c87b7c4e1a0a9d1657820fcb52a16853b4a828243a5a0a6d0e6685b3414a60c330fa982c8c9f4a0832bb4ac7dc42e121ecd0bc282614472d5a958fb8823c411261fff055287514e02a0a090e8487b342a120a6d0f48854cc18a20a530b6d8576c11a615d304ad8236c2c4643c50b8387cbc108a2128bb8ac23c411261fff2b308b43c3c0a1edf13869d8543a121d850f6685424154a0a6d0f48875143c5a15330529998e4c22a1f2f0494877442c4614b8b08acff9c62b21d710aad85d243ab614babb0ac7dc411e2156d044987ffc14121d890a8485844e02a0aa50b4287a14170a5fe50f978294c153a0c3138928571c399a095b059d85622e02b1f710bc48212414927e49053657f9611260c930fff85a143d0a0b850f978294c18620ca306199c4943ea61ccd0419856243cce1cdb0f9d5379610021f713bd28320429c20ae1040482d9c13ce0c170b0b8245c2a2e160105f3830e4c34a46e4bb72c2c0c3b060a590e7351b963a2e08bd108385f9c677677650a7e8580c3ffa14e72fb287d74feca1fed1b76827ac13d20c7304948552c1636089b058c8584c170a1d22bfb2d73c4594d5f658ab682a746aaa2296bbb2dd59439ce1d8304c88550c2c4e1d2704ad8736c2c761ddb11ea8314418221e110b08898d2eacb0b992cb282b9ce4ca1e833cdc5659692ca5cf1192c5259611262ddb3d3887ba413d21fa90ff68f56413d615eb0639859cc11361613059c82f0c6b4e0a52b932c224c2a725fa523e285a745bb67a710f74827a43f521fed04f5831cc13160b1b044d82aa42c261d23054982e14694d5fa58522880349f4b37dd04335de963ee2089320d2825342a9a1d4d0f6b825dc39de093f0f9f822fc2cbe0a6d0e7585bac18e6097304f58312c15362b9704f498694157e24d714b6586963f665e38a0d2d68e43f660c3933625ba962ada0c930ffe8300c4dd166a5844992ee4572e09eb0ef5831cc12e6082b0ecd8cf3415497ca58fb88224c3ffe09290f428b524c44a14f12b9287cf4572e09eb05f5831cc2ae60acb050d99494399609fd0a6988b22ae4b1f7104498eb1c7b8e4bb904b987e2c10962ec905a5831cc2ce614d30b8c8532c2d960b09198a594963f16154b0415853a450de179905525c4963ee209eb0ef5831cc12e61ceb0e858ad3c14d976259ee387e2c10960c730b39827ac3fd61fed0e9482f9418b962258fb89d094572e3ac71ee3825cca0f174258fb8827ac3bd60c7304b9820ac3a162120a412c224c170a0a530ecd8c69cff8b09730ef58ae5adf8b08e30e8953f163ea677c5860187c8c185a0832a3e2ce9347c597bc584788324c135a09890fe9828b2a78b1d09050458f163d5a1748a1e2c324c117615a70ba4937163d5a1f52bae2d8714712e61390aa1856f42b8e3a4d04ad87c8c13f61db8b0e2c55b42c4e1e2704ad8756c2b8e15fb1ce682a72cd8b0c010478977e43aa20b510ba88782412121f170beb858dc3c6e0b810420858242eae73f90ae49dc14990a1e0530625231617761ffb04b4875e2c18b156d34c2875142d4a5a450628826442b2e7d45309c82a742c4e1e270ffe9211412b61d5b175787a5afa8b15c70ee382f1c12b61d5b0bad87f6c2d76097b04fd8589c17761ffb0b3d8e25c1832177104898544c542a1db90fcb82e5c4a922d490f4b569162ada1e110ec887a5cf70a1597242282a742b8e095b0b5d827ec2c4e09a91c4b826e43c7a46f905cb521162d3a15bd1c4b8789c3ab615fb1ce682e5c42921e850fd482a947dee1fecbdc2c760c3b8a16c52ac2856f4712e162704ad876ec18f6177b0ab482064539955858ab68324c153a3e2d1bb482f1ad30b15650b429f2143b06099106288784477aa095b0fed85aec13f60a070b138e25c2a8617710ade8300c2a2609a905dc85512f90b15972c4295fe43f2d4c858a8385c1c12b608db0ae38549cc2715885af828756c3b8e61390b138256c3b7617fb278257c161776) (ReplayFast.packedGroup 6 0x270d0fa987c8cb27a16e30e898329c12b61e5b1b048edd2b27b156d3f1e8256c2c7615c73b0a8780c15397e3d8478855b410ce08330f0182a74720e0bc706188c062b47b08010ac0887b416220c750e589f922847b0a6d0f169d0f2b87b1fff063f822f4a719743d8ff1910f44e1a62dca21ec2004140217e50a9498f74572e09eb05f5831cc2ae61f0b0aa5831ac1636086b29768afd42eea1f7523708548c11820b850b8c58f7610023dc71d6387e2c1096164b04b9831cc2ce60b730ef98322c169608cb0fd5827ac14d6171b0655883bca5da1fed0b2a8afd43f5216dd0bba87dd42cb246e1046087f142e3162dd840087dc42ada0c930fff826b4ecba3dc71d6387e2c2c960973063982dcc191608730479827ac195615810ff6828842f521f5d0f8a900242caa0a0925dc87b943a121d85046995fe43ea61faf0e7190e74153a0ca329ce8256c13f61d870f638329c145a1d13052e825742faa1fb90f70823441511765d840087dc42ada0c930fff878f43b2a159515cb827ac2bd617eb0639859cc16e60c6b058d853cc3ae61581051085ea480120a090e849da54aff266a50fd78234c3ea61ce3127e872cc1706439d054e8328c3a260ca704ad94e763b760969161e50e7611e21dc705e38756c2eb60bbb0ffd824ec12d215090ed8823e2d33b08010ab68224c19261fff2c2687d74103a61cd2476878f43e7a08bd0eca85654572e0c7f04f5857ac3bd617eb0639859cc12e60b730bb982bcc3e161f8b0aa58272c10561ceb050d87e6c2d16096b0e858766c3ae615c92b30998e484921e05138690e34595e083f3df685604c43a491d053695fb43c5a09fd0f698234c154a1f530ea282e0c11c624fd0e59524763ee20893064987ffc2b5a1ecd0b66828242fc20a5304fe872c447020c330a8687cbc3ea61fa30f918744ac43b08010fb88224c19261fff0ea7877f43c2257ed0f6685b3414120a53380a872c418660aa53f2487d4c2d0a15210a819495429d157ed8fb88224cfbda0c92bdf6c7dc411260c930fff875049dda1dfd2cf69f7b614da1d2d0a968282414a608d31d3887d4c13866fc4acf6c7dc43d9a16cd050487f84e02a0aa50fc282ca417a209c0a776c7dc43ffe0a19297687b34a9da0a090f979c054e5db1e85055254bb63ee20a6d0e96854b4141233f10ae882784151154ed84498324c2d9a0a5306199e1b43ea548ed840087dc411260c930fff94e34ca5a0be53c2694cb42b9256612124878144e1a4ead0fc58212c1896164b0639859cc12e60b7304398242c1516152b0fd587dac13361f730b7985fcc11160a6b0ff58586c10b60a2b0b75832ac2caa71ad203685604112a77ad0ea090eb414320a5339e4830cc3d9a1f5305049c054154a1e850f979e1b63e4628bd04ad85b6c2d7609fb04d49f9d280db08010b9087484db5a7e4920245deb610021fff0ac082254875a73c905fe87b3418ba1fe10eba82702875b16cd053685fd4dd716dad840087ffc14021715041f8afd4189a0ae310f68270c162571ad840085ca43e521f9d10f6856042e2a0c74a756c200419261fff0f74827a464b21da90f1487ca43a521f2f0ea7821143c221d990a8187d4c18660b832f968560410d217a90fd78773c138a09910ab2873644cd21506af96c2004112608730f39831cc12e60b2b0ecd8595414a61f210b6693722a65b08011b36827a4b1721f290ac09c2e410e64dc91535594b619261fed04f5857ac3bd617eb0ae4909243c0a0c730b39825cc16e6270d04c587e2c10560b2b0635873ac2d1617cb0e958742c3b361d730f74827a43b521e29321692e34b799642d840087ffc3a9e1e1123e6854e467ce0b290fd7856042dc617a90ee7826442d8a0c511c4a891528f9b1fff35e687cbab79b0a192dda5af3610020893064987ffc3a9e0aa90f088211414020ac10f60876642caa1503044a87d4c18660a530b668aebc14d961cd8400855b43ffe1edf262695984e19a4b710ff6831fc13d617eb0f028593418e60b730fc5878ac16561d730f74827a48162444d0ac09e1343fba0b29058982a8c3e5d70cd864987ffc9e9a0c7f0f0289c34971a774ca7a6ddbc41001774d840087dc42ada0893064987ffc2c9a2d0f0fee82c4c13860aa30b9187cbc3ea632591eac85ca418661f8b04258312c2c960a530639859cc12e60b730ac2821cc12161f6b0b658216c145616eb065582a945d9214b90ba2828243e1209d1053699e242b016c4d84c887362989b1fff0f1e822f418fe444d96879e1369b1a0c92ac26c324c3ffe658d23c6976342ada0c930fff998e44e1a0a9d0b4e92dc4971a0c7ea3c6c324c871a270d29c692e36176615b30fa954e363ffe6ef5063f50e3619261fff2ec6c22f418fe4d8d85d9856ccab1b270d0fa9596362ada1fff29fa853f42b92500d23fa855b411260c930fff82864b61a1e3d045e8ae5c18fe09eb0ef5831cc12e61f0b0415873ac3f361d0b0ecd95984cc721e05054e89c342aba1e030e8987d4c16661f3306198738c14a61faf05c285b342ba657f90b118773c3e5e099113ea93dd2b61b1f710478855b411260c930fff8eb1c12e61d0b064587a2c12960b4b051585bac3b360c5b3c0687cbcacc26639040289c34153a155d0f01829743ea60c33052982e142d9a15d30552829b43b861d45380a878b418fe0a0927ba8742412b6163b0a8487a44c229780dac1a8a1bc3ada1e233b1287fa2a01b156d0fff87b7ccc720a9d0b4e829745a1e5bf525b8831fa8feb1d4f0481958e2b7eb1fff0f1e822f45a1e0c7ea9fac55b43ffe7af5063f822f4ddea4b710b4e973c4feca0a9d04f48c9643a9e15c70f1487cbc3c22084504ad825ec3b316ef59b458286459da583513a58ddb47b857af58ab687ffc3fc662550ae4959843c0a270d331c82a742d3a7dd5235a87cbc194642492b5a8753c758e09730e858322c145616eb1bee93dd2beeb15810bf2859529eeb08f10ab68324c2db609fb0a839f9d412ba3c593b3082dc462b20b5b0fad85d6c11b6093b0f7d945d42d4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35970b1e824e42e6621410adc52d4e12f6157b04ad8756c2b8e1e27309c87a0c2a854d538fff891c46c923bc904cd8766c17360c7304b9855cc13160b2b0ef58ae5c13d21ee9312982d9c3ece09e70ef38305c2c2e1e170a8b82f9cbc721d16b129ceb1c88a64c530ff69b2e415514c539eb182002e8a7162f0e5b978e43c5d445384008f5641652386cb429c300411e2156d0fff9b28c12821dc90414830a4145216290fb38225c3b6e1d7705bb853dc15ee09f70afb85e041882161d0e8e821dc187266a30fd998a4c3e6e16030f088266412f6157b05bd8256c3ab61cdb0b1d8569c3db61e27042388f54602a0c510aa187a44126a1509061682f52c5271f71050c965f412e61d0b064587a2c12960b4b051585dac29d616eb0ecd8316ceec616752589872dc3d0a0aa5380a828243d9a0a6d27718256c140e150722d152c4e3ee208f1044983014b3c6095b0b6d87f6c13f615070b1395f8c14da1e2d2171828243a121d850552875142a660a5304698d99c2f4a64130a8487a4418a21ee1054482344177209c31d38853f462aa0b43045b8544caff217710ed885adac8270c930f1d874ec3ab61cdb0fbd8559c3f4e1f5304c18dd1c396608b70e7195fe42d6d57e38fb8823c411260c930f6685b3414120a530ec49c05418660aa50b42856e413721f230fa987e9c39b61d3b18205678e3ee2163b0ad393b8c14da1ecd2671828242d0a7015055253b8e3ee208930f1690b8c14121d090ec282a942a660a5304568234ca8c542e384499c0543e5a28ed05525338e3ee208f104498324c3d9a16cd2fc18282414a616150ec4830cc3e0e15090fa985d6c14ce77c4bbb1c29dcdcc60a6d0e669058c396e0c050551857242c9a093105dc827ec2bf60bfb04ad8756c39b6163b0aa38569c107608c7323185dc413ea1d0d053a5058e3d0a0929291182a92dcc71f710449878b4fb46095b0b1d8569c47aa64630e5b87a14154a153305248294c141208ad046987424a8c70bf523515918e11e20c93060282a8c2c9a093105dc857ec3bf61d5b0bad820ec3a0e0aa7053385dc4162673a30ab2884a43e664ba3a7e285422e74716a50522831144bd246a2bed1c27ec140e150722d1830141546093105dc5168e3ee208930e5b87a14154a15c90f02875142a660a490ab28294c141208d30e8485512cd477ef105fb51a8e11e20c930b1d8221c188e15a70a8485a543ea61e9104c1822d2d9470c010fb8855b411261fff24018539439ca0ae50b728779c3aae0bb70ab787c7c113e1e9f0acf85e7c3f3e1f81050e854743c3e0c39328187ecc9986162f25e18313cb2fa1e8504949470c12e61d0b04a582d2c1456176b0b758766c2b921e05055287514d04652230536854cc149247c305298282412b608d30e848281c2a89522384499308c179a62250b6987fa450dd4c238fb88224c3b9a0889052982464298a1fe8b411d360c2aca095b0e838756c170e47c30536873342baa09d50f70853f4470147c38fb8878b4149253c53e8152f0e2c061e110eea8761c170e178704238256c3ab6175b0e6d8569c3c4e09bb05bd8c0542b521e450ecc5470e3ee20a192cbe87a1412e61d0b064587a2c145616eb0ecd85724154a1d45380a828243d9a1dd1054487b84406a6cc3be5282b3a99870c0529018313cb2fa09730e858322c3d16094b05a5828ac29d616eb0ecd8316c9a0616750ae495d0e3ee208f106499f10c3c7a2b97372185a14188a0a4505529c05414121ecd0536878b4fa06095b0b138750c13061f530ed387e9c3ab61cdb0523874ec6daa0b34b721d360c12b6163b0ad397e0c14da1e2d126a9f40c13221d0905679c494904a6224be21c324cb5064d8304ad858ec188e15a72fc1829b43c5a24d50e9a8264413060acf0fa98234c88f95f838fb8823c411260c930e6687b342d9a0a09052987624186615090fa985844180677c50bea8eda42ccd4d838fb8823c411260c930a838761c2aca1d45055282e143b0a0a530504830cc3b121f2d0536873342baa09d50b088300c68315a83840087dc4112609ad0b4283114148a0aa5380a828243d9a0a6d0f16854cc14a608ad29769f40c12b61d870f638ff34145a14fd0aea8e9c43dc20b19054487fa416ea3dc70fc58592c18e60b730439832acfb121580be81c23c42c7636d5126a5340e2a3e15c92a81c24c48a056503bf788317a8a071fb30551859342bea1d4705a387d1c118e095b0ead8236c39b60afb041d82a9c2b760bfb0bb882c4c13520bb90abc824e2a40716030f08877543b0e0b8704238256c3ab61cdb0b1d831ec3db60b7b11ea9e95290071fff26f287efc10fe1e17041b873dc3bde0b3f0b9f826fc3abe699d0b3287994134a0ba504328576417b21dcf0ea79f2943e5e597d04b98742c19160b4b0515853ac2dd61d9b062d995f43dbe5bf51ee387e2c1096164b0639859cc16e608730495832ac91fa1ccd3e7e831fcc5fb09310f30973f2f9fb5cf125b8573f62c9a0aa31687993f4a9fb37dd1c83593f62ada0a1504ae877d47c9a1fb8a47ec7dc411260a6d223e82a4c170a0aa5311282924115a437d0a948278412320a890b8c85e64622a0afd058a9255286fb08010ac085c542caa08150ece85e7474e1657d8b3a970f43fc6497cacbec77ac572e3ac6a4bedfaf47b8e3ac718d387e2c1096164b04b9831cc2ce60b730f458232c2dd608730fd5827ac14d60cab21de85a7417ca1655343e829b488fa43ad15fa9bae288fb0893052987cb49771687d840087dc411261ecd0b668282414a61d89061991ef42b020b110b909f9228f7b0c930ea089c343ea61f23145e8256c717a3906a1dec20043ee20893211e87fb42b5a1ecd0b6687ea414120a53380a87c0c2cb2382d058882774bee97ebd860087dc411260c930fff878f43e7a1d9515cb827ac2bd61deb05f585fac18e6167304b9855cc16e60bf3060587e2c10560c6b0e7582c6c2d161d9b0435875cc4b32423d0e6687b342d9a0a0905298548c3b120c332d1e875042a5214e90ed482ea43f5e) (ReplayFast.packedGroup 6 0x9730439827ac705a088b042d87cac572e3a7105448308c16ea15d116da8abe42ca9671b84858542c18e616730e758596c14da1d3318b858c6e100208f1064985a943d8a09c50b62854243ea60acf0e8485844186215a722818256c2a3e16db059d85aec13f616271c83831442b1209a904e187444399a09b90f3c8f4e4189a15130e8f8750c160661eb2bf59efac2fca501b0639821cc2e9615810bd485962a0371f710449873ac3f360a6d0ae993fae2a5a1d2d1b0855fae572e1f691be4857aaf7d716550b8a82c54bbd60c730635873ac2eea17f50536577ae10021f7104398242c13d6158105048b6d42a521d2d062e829b477421feab0f5c7dc416561f2b0639825cc121616eb0504874b414d946eba1d58300411e20c9323358754416a2175105c0854dc172e1f9739fc85724f6d60c030ffe97dac397a16e31c4b8589c12b617fb0ad38bb342ef15f6b8ab69ba94153a09c50e718771c74d21778bdb5c324c96a6656b3ae285a94148a47c50ade8e25c60ce16270fa98256c39c63bf0b2b5c55b4103a1e830b718550c2c4e1e2704ad8756c18f617fb0f5d857ecf4aa177904d485a941371466b8478855b4a0d60c030ffe8e9342b925e39053782abcbeca4fa92174830f43fba09c51fee83114587a095b0b6d957cc6479506b8ae4823c419265e39053782abc9f4a270d22808c0542ca60a4527d48ff743d461ec50419830b4787943ab8fd99eb42fb5708010fff9582c3aca0b650bb2823942fda15e70f2b8555c2f6e166f04b782c7c2e3e0c9f054f8267c3b3e0b9f0a8087db42c3e0c3927659d2ac95571e1119dd9c5cc2f4a23d50b1d8d75412b61d8337955d2ae109e532b2855874ec39b61fa7118093cacc156085ea855c8f54fc5560ab8b1d95ee412b61e833795c589c2a854f2b84d9822f44bb61655048f832ac16e6164b04f4974cc6751532b8b6d8776c12b61cdb0ad38749c460273f91c4b8217c3c7a09b312ed85954123e0cab29b982dcc67526690bf15d58ac3c7a08bd042f87ecc4e6d562b8b2a82cac2e561f2b0655831cc2ce6097305b98242c2e96099b0bf98222c3a960a6b05158592c48e209e90f74824a43b5233bb0fb8823c4112655cb062887b842c2215090ec4828243b0a0aa50ea28c554399e14c50bcc8294c16321dcd0a6982a242eea167104185572e3ee208f10e88826443d221ccf0a8487424141208c505528586414b20b033cdc53b2e29fa1603060187ff4109e3a4d28c58744413221e910e679a52c2ada08930649858ec3c76093b0e9d8256c3ab6175b0e6d85b6c2c4e156705e387e9c153a23010fa98e25c18661e3d0e5e85954bc96085f059587cac11561d8504d9831cc12e6157304cd828ac2dd6169b052982a942c261cd30ea28d71ad29708f10a8487424cf165e4b045e9869410bd5e4b8fb88224c2caa0b2b0f95822ac19560c7304b9855cc16e6090b0ba58266c1456169b0b258282448e209e90f748231467520ba9055287abc170a161905fc8294c14b20c3305199ba941426085f0fd99874acf171f710b6d8776c12b61cdb0ad38749c4602389739fc878f410be165504d98976c16561f2b0639825cc121616eb0504823144e8d518b8ab68224c192615c9137e95c2c18a216db0eed8256c39b60c470ae38569c3a4e0a9d118087d4c712e73f90619878f4107a085f0b2a822d413660b2b0f95822ac3c5a0c7304b9855cc133616eb0b4d8294c14da1cd30b0955c2e11e21ee10b08854243b121f710b389869410be09b3045e8976c2caa0b2b0b95822ac18e616730ab98242c2fe6088b0ea585c6c2d360a0911c08584c3b0a08310e91877341511560b844987ffcb76615ed0b3e879f43afa085306298285c2bae0bd7047b87bbc2d3e153f0f5f856fc16da095f061c857246776700bb8b98253cbc720bbf04d9822f4f2e615393bb98300c3ffa5f651d268d40c87e56bf3847885a94188a1cb30f568542287e708f12af98314499e61e9106228f0f2abe70c010ab6830442c221ed50ec89bbcc2a82155b19988756c107a0a470b9a5bbce180208f1064987a841542173505238791c3ab608db0f1d8769c157615090fa987ab4178a1748a679c23c418a21e911e1e8a2f412b60b3b0b5d827ec164e1e610402830c413521fb90ac487f3476717773ae99995caaee7163b0e9d8256c39b61627043387e9c401a3014a9b9c5b6c3db61ddb04ad8756c39b615a706338749cea656573856f859c47b8579738597894a450de367d04f45c5ce2ada16030f08978e4e4e64b330628881bc3d061d830b6d87b6cbeca095b0ead82574435d72738ab6826443d2260731c4b8550c3d0609352fb28797412ba1dd50ec38211c12b61cdb063d82dec5b29607384788589c3c4e095b0ead858ec18f6157b0a84830642c8a1598add9c7dc411261fff3b59824142a0a1d050f738215c14ae1eb70adb879bc29de16ef0af782fbc2fde16f10eb78ffdc18721e3d157b8307c3f661cbd38bc5dace10021f710fff9ff4c2d020a510bf885c5c18ae09570b6b8775c3fae0c37051b8780416020b57061c8572467765e39049b826cc117a21070fab98ccc3b2e596504cb826443b064b330b4b824a4feca09e93599cb76cf4e14b338b0187844711a1542b199d94ccbeca1ffd2e99d3e948a02270d3a99cc054aa670a451006594ce11260c930fae87a0cf06616973fb2914044e1a1fed1b768550c13d615eb0ef587ba418060c730b39825ccbce21f530f158226c3a561d9b0619820542c260a130529859546a4e080d044a5e0ce2c061e1104228550c3a4e3f4d0e6d82a4479b17fd38fff9a14c156609b3051285494bba6094d0f6b875dc39de1f1f049f82cfc117e165f2f1c82afabba71fff1f0b9354c2e86163704fb87fbc2f3e14bf0edf87efc14fe51d3af1c82d7ac3a70c010ab68324c103a1e830e5e8750c66622f170b138789c124e152704ad8756c2eb608db0b1d876ec15f60c470fe38569c12ce173b0f5d857ec170e17270b5385c1c47aa61790aa0826a415220a950b50822d4639a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16af04948eb1c698e0973042587bcc16961673048c85b2c2fc208c10b9c5fd9e10021f710b28825442d2e1d970494827a458921738adb3c858412161d0b0639825cc3f16597d04f48763c171e0b291a6c5d59e11261e7d0ebe9e5cc129d79678fff87efc3c2e1fd70e7b857bc133e0b3f0f5f831fc3e5e1faf3b33c8584117a34d9048582ca418e61f8b04f45299e11e20c930fff9aa9c2d4a1ec504e285b142a121f53061694e9c3f7e1e170feb873dc2bde099f059f87afc18fe1f2f0ee788584117a090b0e85831cc12e61f8b0ef587ba464b21fa90ff654e9e2ada2b3106018550c106617dd0b2e97d92eb4f0c010ab687ffc3aca14e505728779c12ae0bb70f3787c7c2d3e159f0bcf87e04143a21610e85825ccb2fa0c4f2d53d480c97856aa78fff998e48a02270d17ee931ec2aca7b270fdf8785c3fae1cf70af78267c167e1ebf063f87cbc42c208bd04858742c18e609730fc58226c3bd61ee9192c919c28e4f15dd0ff65ec9ee2e62b311bee855b419260a070ec39849c128a1f53180a8c5643ffa155b0fad82a743ab608db0af1830f43ff61efb142a5849e11e2156d0649855143fa60c030aa185f74beca1e5d04ea858d4126a31590aad82d6c3ab6175b0a5d824ec2a121db10ba45d09e3e9e0a7f0efb82afc3a2e085f060f82efc126e5027acbe8cc0442c1402790b08242c3a160b0b0639825cc2ae61f8b0595879cc3bd62b9704f487ba498a61fed365c8e1b2fb8f7dab0e7c85c94104a1625057c877e43df269c7376394b1ad38f1fff0b2b876dc2ade1def050f87ecc18726578b763c7ffc13ae0b77044f874fc2e7e1cbf0b5f8797c3f660c3936bc54b1e1802156d0fff9fe1c10520c290b148225c29ee0af70afb821dc17ee1cb70b5b87ecc2b920c392ca3830c4968e4a470ab28541c3a0e095b0ead90a1c2bf61f230adc52d1e11e20c930b5287b14138a15090b1d874ec12b61cdb04fd87e9c2b721f230fa95651e11e20c93232385a943d8a09c504dc827ec3bf6095b0bad858ec2b4e0a6725d15191e948e156504dc89fc43a0d4a4784788324c148a0c453a2382de43af21ce30ed88d062e88f08f1064987fec100e1d5b0bad878ec3b4e1cbb2823c54243ea61e912bbd5fe1e2ada0c930fff9ba1cd30e1f1d056185b0c3d861e37060e821fc2cfe0caf0fd995984162659873cc38798416e255879c6682ee4108a09a8bcc3cdf742d7559879bee827ead30f1fff354385d5c3ebe1e1f0eaf830e4bd0f1fb334bc5ba1e2ada1fff058e85f5c137e17bf0fd9830e4eb716a87a33d859943cca09a505d29c21a850f08f10649858ec2b4e548726e285422a90f0c930ad38259c3ea61ce310be5a21e3fda1f03062c5c21e11e2156d044987ffc187215d905ec87efc106e1cf70af78267c2b3e0b3f0f5f831fc3e5e1faf0ee78753cb7f608d30f918c5643cc20b910f2d8556c16b614db04ad8756c2eb61cdb059d827ec194e08670a5d824ec2f8e707b0a84876c42e921e2d3a0382dc416261fa30b7182a742d3a1e03041987334800d74078ab68224c720e1fb90b4e8780c12ba08333b30873343f4640078536873ac18e609eb04cd8e0b43fda1f03052951fee3ee24feb044956fee6fba4bfab5fdd016c3ee14bfb859d8329c4dfa477b0639827ac13362b9705c8823c42ada0893064999dec96f60aeb0b75859cc12e6085b06258c5642ab60b5b0a6d8756c2eb61cdb0a5d82eec3ff60ba70be387d4c18660a532bbd854242c220c310ac4873343f425f7b047c875c47fce0b1304e1859742ba60a9d057e87d743fd95f7b8ed4825a415d21f5d1b7855dee3b6263c4b3bddadec1925477b8649873ac96f66b7b8e719563296f70c932ac687e4411e25d7b23dd85422baf7156d061885624399a0a6d0f168c5642ab614db0ead8736c17761ffb0ab385f1c39660b83054e8b554194608f90eb882c4a8cf70c930fff94eec106e159f063f87cbc3f5e15c913868bf74971a4c7b8478981ec148a15650f628a2f412b60b3b1e1e9c1ee2c220c3110a6581ee19261f5304e28df7411e215070ab283114787a47bb8f48876c43d5a174918ac893e4297553bb8600823c42ada46eb0eb28539439ca0ae50b728779c12ae1d5705db879bc3e3e169f0bcf87e0414820a1d0a8e858bc18be09af2901857243f660c4f3c1d958ecaa7660bb3c5d85594188a15090f48876c4878a095b0ec387b1caa063fccbc5dc541c2e0e095b046d8569c2a4e3014b05dc234c148a15650a838741c2e0e095b0ead8236c170e0c670a9382754ef8a15430e669f40c16061d830f1694e7414da1fa31216554ee11e216a50f62854242c221dd50ec382e1c3f0e095b0ead8236c2b4e1e270b339df146029563b8b1d874ec12b61cdb0b5d827ec2a0e1627065387e9c13523015052287c8c2aca39070adc825e416e20b12bc1dc224c192614fd060191d6c2c761e3b0e9d8256c3ab61cdb0a838761c3d8e162705dd87fec148e15670fd387d4c1866098304e28738c39661d430b9a855943c5a1e3d0e8882644159e096905bc823e439721d3122818547cf78a15d50f7096b6c62e216cd0b248f82414a55adb8fb88224c14da1ceb057585bac18e6167304b98242c1516174b04f58266c11161d4b042d87cac2c920a530b8c828242ba60b690e9482a2416ea165916da85b742ca9475b84788324cc6366f9b0bc19c56c12b615070ab2831142a121e910b9a8291c3c8e1d5b046d8769c3ace1f530e719afcae2b71f7106498311c2b4e09670b9a874d43ea61d1104c8878b4195a1ce329ce8b2543a3e6bf30e848584418621d310ab28741c160e1d710ead85d6c2e7616a70ac482c4c399a09c3280d831cc80b7090b05458592414116f9b86499ce6c12b615a704b387d4c13061ce30ea19afcc61d1739b840087dc411e20c930b6d8541c2c4e15650ea183114160609830ec1854243ea61d890f48876c43b4e0c510ead87b8429760bbb0ffd923142e9209690e5c878b411f245030fd18547cce360a090f66829b439d60aeb0b75831cc2ce6) (ReplayFast.packedGroup 6 0x1fa504b2930bc13221d831774831445c6a16db0af48256c775d4c2f9dfa8256cdf9e2e450f2d82d6c12b6175b0b6d825ec2cf6350cb017c550c16861d8313fa9bf3e12f61de917228a834133167cf93fa8589a8f9f156d0aa182d0c2fba4bcf85de82a72e79f230129e7c2e9c2eb60b5b17225f73e3ad2600f056c827643db268cf30e79273cbd9e1f8f0f2792d3a939f1fff0ef785cfc969d61cf8ae78533c3d9e614eaf67c23c419261d83216792d3c2e9a1f4d0a668797c2c0609911f0687cd45ce21d86a167c23c419261f05044282a1416de1e1104c88580c29b26b4f0acc5a33e1802156d0fff820a418520a29057b821dc3e6e08b70f08826442c061d8304cc82364d69f266904bd52d3e2ada0c930fff9853c2efa08fd0beb826fc3c3a155f0ae78553c3c220991125a92ccc18a21da5352785b6ac29f1fff3927820dc3c6e17572727c7a5c2b2e1e1104c88760cb01e15c925995a93e12b6177b0a6c5c93e2b92424ea927c2064c49f099112665093e3ffe578f0acf8757c3a9e1dcf0f08826445a05444f844987e2c14960c730ab98266c2d36161305098298c3cc60a530ae18dbb2ef1f4b8d064955e3e2ada530f060e824742ebe174f0be7878442c0609910ec183144966609db0eed87ecc2eb61cdb06138749c14fa0942b4c7c55b4406a3bd5331c8256c2c4e15430ffe8300cabe60a9cbb47c23c4192615c50ee2854242c761d3b04ad8736c2c4e1fa72147ce5a42a857c8f86009323c2ad96c8f8b1d85422991f670f38b98539415ca5202a247c54242c220c50ac47c224c2c260a130fe182f0c14c61e63129d5fc3e12161d0b0639825cc11361deb3d7359c3e1802156d38b98539415ca1f81050e92f0aa61f156d06499f83c189e0a4f0ac7998e48a02270d0ec188c043a861543052e8300c153a1f530ee2957cc40697e0f8ab68324cd81e1e1f0b67998e48a02270d04c88760c46021d430aa188cd414060c3d0fa9877144ef96c0f8600855b4d9ae14e5057287e04143a5aa6ac07c76943f4a0a6504b28ab5418a1600f8fff9f71c3e9214c9065283094124a0b25297b939dca7ee0bd70f77854fc9bee1ebea9fbc7ffcadee75f704f38305c3c2e4df7861c993daebef1fff3f7b927dcc9ee0865061c821fcf56d49f784a685b5c2aee14ef3fab9bb1afdef0905062b826dc39de7f5734e355bde10020a5105b387c5c14ae15570f6b858dc804d52f78400877243ece17170adb85edc3aee08f704fb9009ac9ef156d0fff939dcfcee1f1d0ba18545c146e1ef70bf782e7c117e15bf043f85d7c42c2424904858742c18e609730fc582cac3ce61deb2cbe8ae5c2e9e09e90f74878442c061e292629876a48e2e1d990ff6859fc3f4a0c690fd49b4e2fcef54773c6b87814f56d4e778b3e8585c3bae1f770b7782a7c127e1dbf374388584117a090b0e85831cc12e61f8b0ef599d5c4c315477b79b901dc12be4f373d5b82efc14ca0805045e9c5cceacd4077840087dc4ab6e14e1057087fc41012091705f39eadcc34a0a65040285fe43a2e7173057385b9c117a14e704949705c13d155b7bd5b82994100a17f90f02906dce2e67427045e9fd9c8fcd41b785ab82d7c2c3e1fb70b2f87d7c3ade15af3b33878baf56f1fff239b992dc18720bd90fdf8785c3fae1cf70af78267c167e1ebf28138753ac96f08010fff93cdcde6e5e870fdf8785c3fae1cf70af78267c167e4026b79bdd69c3c3d4f378fff85a7c3d7e61a504af51cdef1ae0c393a6b822f4a26e6d373e6b9779cb46e169f366b8257ada6f79370b4f9a4dc8a02270d118091d5af26f5a3722eb9779ad26f169f04af9d75ceacd51378ef382f9ccc72450113868bf749f4a26fd11809505ce2e64c7b23ab568de11261fff35eb87e2c10960a4b0639859cc2ae6090b0ea58586c2d365ad70b099175cc72e7fd720eb88584132623cd0ace827f2ffaf1f1f0b2f998e48a02270d17ee93e944dfa2301263d9505ad7af09e90f7491c5cb5ae45d731cb9075c3e3e165f13d49d75e4e1a2fdd1180931ea8baf095705ab9fd9c8a02270d17ee88c0498f67e56a0ebd8e5c42c21e6f0eb785e3c4e1a2fdd049488c0498f6082ead6bdf35cc5ae21610f379b35c3add62d78f8f9b35c2cbd7cd784ab82d5cd9af270d11809c5cae9af1f5f062f92b44e2e67426bc6bc7ffc3c2e1fd70e7b857bc167e1ebf063f9fd5e42c208bd0485831cc3f1609e933abd1c5c3dd1475784008224ce84e08bd2a8b9f95c13da15ed0f3e875f410a60c530aeb8253c2f5e216104858742c18e609730fc58552c3ce61ee911fb8a262fcaf08010fb887ffcc72e16810f408794412a20bf10bf887f5c186e1e010b4b85e5cdf2e09e90f74874a417520c6904cb87fb43b0609eb0ef58550c18e609730a7e82bcc2a96094b0bf08a7c2df2f1f8b0425831cc2ce61e4b0f6585bcc14f234890bf08298c3fd22426b1cbc2004bbce58970fc58212c1496164b0639859cc2ae60b730485854ac2de61d4b0b4d832acae2e161305099f25c42c21daf0b278798c12c636ed0e9496dc42b3a16550b8c82254140217e0be4bc7dc4112617050bc785abc3cc636ed0e94856742a31589784f487ba48e2e5717378b8858417de178f1a6385abade2f1f3f0ed78d31c2c9d57178b3782c7c42c1471784008242c3a160c7304b982cac11361deb1afa8584c14261f9d0aee8a91c3fd95517840087dc43ffe0c8105408538415c21ff104048285c3c2e09170a7385b9cb82e09e90f74874a417520c690ff68739c13d61d8306398550c2a9614fd19d35705e149624270ab98298c9f615417840087dc494ce796738b98acc4e84e1e3d3ab39fd9c8fce14e105709bf9e29ce0ae70494827a46cfa0918a3f3c2004bbce45e705b285d942cde0b1f0b2a8858464d20b2aaef3c20042f921eb704bb8f7a45a322160a2f3dc79c2eda1ced15d48dbb413d171e7b97396d9c4f521daf0a97827a43f160a4b0639855cc13d6169b3d73c584c14261fc32573c798c3fd972e7840087dc411260b050b82820bc2f1e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14db04ad85d6c39b616271ecc57ffecc7226af18ac8796c16b629e104ad85d6c3c860ca705d38b162e7ff0c010ee082f042ee209b90438824e2dbff36491de48cf9aebff6639337f557fe2b1a1e8d2d7f517fe3dc608710bbc567fe3dc608710bbc85dc439721e38b0ffc2d14aff20ba91b24891c43dd27fc50ecd55bfe29c6639eb37fceb442ad946ff8ab6938e466ad5aff8ab6938e486fd4aff8649827143dc61f530b9182c4af9ff1d89061985f12d9ff33e70f748c9643ae60c69227fc2dcc2fd61fecac7fd5c94c44968ff8a7185ab417620b130bb882bd43e197f7f84008ef246c9209e90f7482ca47b2d677f8f71821c43ef17b7f8551824c4a2ea0b12a5bfc28c4a6fd737f9ba387d4aa6ff0c0112748562286ff66393ebfd21fc62b15d7f84788324c2d4a0c450522949fc2a121f5305d88d182d2ff1e990408856a2e2ff08f10649999fc2d4a1dc50ae287d4c2a1217230501893c2ccff08f10649855942c8a1e450a848c2643ea5527f84788324c2aca0c4505228a652d8ff1ef9259f531fe10e61d73063982dcc3f1617eb15cb87ba2d0ff1deb259f521fe3cb60b5b1d888256c2eb608df065382e9c7d414fbf8eda9aebaef7f17b51ffa9667acf7f08e73cdf856349b7e0acd04f285354135615ab0639859cc13d6172b1c6b536febc720be6badfc224c12da1e6d0b668d982f37f17e70b2697afad37f099b0ecd831cc12e61deb3b48506fe7cf22d79182b57afe2ada4e393b5f53afecd7e56bebb5fc76d4a17d56bf923898afacd7f1ceb0b75831cc12e609eb0f958ae5c7dea218eb15fc224c12da29850f36572fe139a1efd0fb885b542cda1de11a78512fe2c061e111fc6562fe2ada151110738e052e17f0931349f542fe62b21e5b0a6d8256c39b61627065385f1c4c11573f8f2d8536c12b61cdb065385f1c65414b3f84008ae5c64b209e9166987ba2fa7f1de13112574fe3cc22988b69fc300411e21d512a9fc300411e21f510b04830e453cd693f84788324c2e9a08cd0e9782a8c57fd7e3f8ea18f4843a3e2466a71fcdfc42b71763f855187c4c6fe20bb8a31fc324c3c9a1555054385a1c3d0e095b0bad8236c2b4e09270f5382d0c3a863c5904c18ed02887f77df1db85e0feefbe3158ac1fc77ac153667dea41fc58ec12761d3b04ad85d6c39b6162705e387e9c45c977df85ad88e64666167df98848584a8fbf0b5b11cc89912b7bf0c011710823c297bf16b513375cf7e170a1efd0ae958f7efdbe6ddf0ad094bdabbbf1da11e465b77e100208bd335187684174259df336f85602b3bf0c3928ef85684e8be44dea8efda33c143215a134af5fb7e15b209d90f6c9a33a9dbf089304f58266cfb5d66df8449821cc3ce60c7304b9820ac3ad61ceb044d8766c2c260a130ae185f0c14a66df10b19829b289bf080104498da2c9abe2ddb3d38827a43dd21fa90bd487fb413d617eb063982dcc3e160b1b044d875cc2c261581059482b0429821d2305698734c15127424a6afc2004b9e209e90f7487e743e5217a91b165a57e3ee208931d638b76cf4e234c716d5825cc6d861fcb051585dac3b361fed2bd7827ac2bd60aa50639859cc113635a70b098294c4b960a491a935d17e758e09730e8588584f0bf685f35998f71ad0bf173d16769fd92e0bf09d90f6c94c3ac0bf0c010f2d82d6c12b6175b05e085b6c2d76097b0b3d9e9542b515b9f851885622d73f1dc90fbb9aebae73f62af19c49a67ac73f09831aac50e7e3b0609910b9a8291c128e1d5b0e6d829ec39f6524ebccfcc25c1925599f974b8b912d33f176104478283c3d1e0c97054b85a3c11ce170f0f0785fdc2a1e1d372c379347c14ca0805040787a14853e09b313c450a7e2ce227890bfc998e4181e28bd2f8f8c56412b60c0319988589c2a861e3d0ec19623c3fee16d92b7757c7e2ada0c93145e8c56412b60b5b19988589c2eb61e3d05d39623c3ea630150619853f43ffa29713bf75347e2ce2561eba8fc23c4132215c522475147e2c761e3b049d8256c3ab6175b0b138559c178e26f10aa15787e170a1d8505e68b8b2ec3f27e10aa15587e192661a50ae48bf74b30e798727d291404cc72270d04c789bf446022c7104d9878f4c5de080f0f429a7bc3ea630150619853f43ffa5f650fae9dfbcb11e0c0f04e291bbaefdf080104498226c19360c730b39827ac133617f30b6587fac10b61fed0529822a43f8633e9062e852e43b9a16cd0b6087f42d3df156d06018550c3b061e830ffb8d5542db2165d3377966bc181d56ef85a2956bacddf7aef2377dec9c7fb97aef847885a943d8a0833061685422a5df0bc321d758bbe11e20c93263d8303cccde15650ea298dbc3ea608d3060194e9c2a861ccd06168760c3d0615090ffb8d5543b1216d90b4e8a26c124a21612ad78742c142609730f31877ac3fd9636f8600823c419260c330b2982f143b8a30150a8487fdc3ffa1d09061885b64bcde161304e187ee4178209a8af37c224c113641af063982e144351666f8478855b419260a45062287d4c602a150904c187ff43d5a1e912fb287f74107a6bf3045a8759c11b61e46ac37c73e4c34a15c917ee89c34131e230104fc85be4101e4c7b06075debe18065532abd7c224c170a1d85052982f34e2496baf9ffa99f3ce55e53cf117258ebe4fea0ca6a1d7c7f0cfb5f0a53043187fb2db5f0b3d049e87fb2eb5f0c711550556be153641af04b9853244ee159af85a29623cfe1e0a9b10b0825cc4ee141af8fb88226c15360c7304b98242c14562161109051abe2cc60a12bd57c23c4192614b305a485f12e55f156d0b5e92f3ac55f39893e5750abe167a588ebe57c55b4e15e160304018543c2ebe1e1f33e78ffd4153a16bd39e78fc32e15f7f2f0f478243c9556150ebf97decbc3c22175f0f0f99f3ca79e23011ffa91f3af65f0c010ab69c4bc29ca1f9f0f0f8f534561a1d8705c38211c12b61d5b0e6d8569c3c4e0b7b180a879143bd22134b897d9f3ccc5e175f39e78550c168647cf0ec18571c12b66fceb317d80bc3b4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29690b5085503774308f10fd28299412ca23010ad38769c174e1fa704ad8756c2eb61cdb0fed82cec29760a470e638229c16b61d3b5ad0b5d044cc23d38dad0c300411e20a310f18855c42a121541055683284192a75af045a89a84191a1ec50f4182f8b63438e212901857242cea158d062795d0cb881fea1fb90876d4fb8e69bf50c08bdbc3cda096d0e66b82850d428e2110708fb3c8e8234aec350df4c460920c9321d5a52843ebe0aaf0a9b857245fba6639228089c349f4a4c7b137e9f23cccde0a6f0fa785594a74e34c70ea287d4c6c920c330ee29209329430c010478872f4cdfe15c704ad85b6c2a0e66390ea882d442ea20b810420858242eae15c93062782862ada0c930f8e82b0c2d861e370b3f828fc3f661e052b30831341625f7218600855b419260a8d0ac687a3514420ac30b6187b0c183a15df0b3f832bc3f661e05049882c4c154e1d5b0f5d857ecab0e0bc105dc7f48660920c01047890ead4a421d5105a8854dc11ae553f337f85725cd8215c6d290c324cbd0e1f5f0557858fc3bbe09310ae49f23c517aef41138693e945fba26fd5ee087d3c12b625e93bd785b6c3a8a751f0fa98d92418664824c710c30042ada14e50b728755c3f020a1d0f0f8547c18be162f0f0287ecc126215c93e479140b14430c010ab6b20843f661e056460853942dca1d570a8f858bc3a3e09310551857d43a8e0b4704638256c3ab61cdb0b1d82bec298e15a704b38741c154e0bfb1510975fcf6fdc821862f87d7c155e163f0a9b8777c3d6a08050498a6705af8215a50bd28a8843a765773241f8736c2f061fa7228f75f077b821f8b06398532c3d960a3921748a2f45fba26fd77a0914044e1a666f04ad8559498f617710b6d9d47c14de1d311a4487f3b7b831ee90ed4b67043f9e3dc705d487d3c14de16030422a9b0410e209830f418f4e47d6a974113c6767063b06dec0cce0c30043f4a096511808569c174e3d3904ad85d6c3f621fdb04fd82d6c2df673ff0aa077b074d821f4f1a63829bc10e216c51e9c9147c79ba2a217360c256d0081a6c18b01821142a86577304938fd345442175b0fd8830ec2ee18ac18400828942a4a24711b248ef2413361d9b05cd831cc12e6157304c582cac3bd6597d259f8ae5c13d21ee9312985eb54983b8c10f6087ca4483e0a54dc60c20042b020aa90f908217414a9c8c18600823c43c0a5aff0ea882d4439ae08d70ae48c35c2ee23a89337f77d061752444f0f747bd066fba1fdad7a0c324c3b061dc521477dd06ec3e163adba0d1eec3ea5d7418fe692dfb2e83156d0aa18c0543b0617dd0be68d55412ba16a304198219c2cce095b046d831ec3af60c191ae478d063b1a2106d1a0c580c7c19c3418bda87edb06830c7304b985bad2281dd4184f5877ac18e609730e758742c3b36258edaa0ca73dc602322f04b6879b473f20c7305958e0bb72831fc30ff6765066bca2422cca0c8385d3028280d4a0c7dd42eea08230be87c5070c02663912c0745063c7a8600c8a0c2ad56301e141861ca8506ebfe8600e0a0c30e59c818141855a9f73bfc8308930b098284c3b863e68f720e29044cce2300e720ddf7c7ee18e418449821cc3ce61d730639825cc16e6089b0ecd85fac62121613050985f0c3b867daee520c5f0c3fd98a41861c89bdc7ee1b24197f482753a4831d5105a885dc3c4831df97d00689062f76b0810fdd609062d1e0a7f0efc8d7d3b883096d10fa879b3d883310910836b10639be164d285f631062d961673064d6d1063ffe0ad90b3287994134a0ba50432b610418721ebeec20c7ffd5082e841861c82bdb50830c397fc0721070502474104f585604669e0c730fc5878ac39d636cec020c7f6c2ee1ff818fff821fc106e1cf70af7877bc133e159f059f85cfc137ee780cbc0cec4472b1e7818fff8576417b21fd90ee78753c151e2a4f1a978757cd782d581063fb3604b2fa7ca517b79a6fc12e61f2f04b6879b43a161ccd1f6798bf43dbdcd8184128589415f21ef93843756063bf208bd3c2f796063ffe2d0f0f6fa6604107e0c4d19708c563330320e13c207a606539e09e5125c831543d3af700d8c0c242c1336258ec8c0c324c2f1a2020d0c0c20054d02968104aa8795412e60b150b8a879cc3bd6230ec740c25b43cda16cd0f6691feb2d031d0b0b75946034d030b2b0f95831cc12e6090b3ac076a0612da1e6d0596a3203550309eb0ef5831cc12e61ceb0ecd9d6fb25031e73198092903450309d90f6c9393b0503080104aa879542fca0be50ac087c543fd9cc819ffa9cabb1903172d18b87d20614223888da40c224c3cfa157d5f808257c114a3b82c240c242c2e160c7305b9873ac2f3624710f36722062d221508c440c329c2d4eb08184ad85d6c2b4e09273ccf68206192614c70ad38e6a43ea5bf01b0488223bbe0315a704b38319c160e717ee780d3efc2d1d8f018f8fadc03ee0314dd0ff66dc069f7e170eeb80c2ad4fb9ebe00f380c7e2c18960c7304b98242c133616eb1ae766c069f7e098ef580c9b543fd9ab01a7df8283b96034fbf047362c069f7e1d36f980c7bf4170a1518e980d3efc111d9301a7df8543bc60308730f39831cc12e61ceb0e858766c6b9d9d018b9a87cd4155a1694e680c324c3cb60b5b04ad85d6c10ce0ba70fa9829146be185018f2d8536c12b61cdb0b5d85f1ce55e09a8e480c568c13461d02f880c2b5c12ee1e3f0f9f82afc6a1e2f150b2f60406192616a546006f806296a16b531579a67bdc035e1f05526b8062f8e1cdb0a6d8e563ec0339591d1082e9bac0315e115546580618728600f300c5a34159a2d9712ac618063b6a783efd00cc4244c32583f050987ba43f3a4726e500c733410658a01a27f875cbe4030893064987e2c18960c7304b98266c65f216eb0529859b418661ccd1e9487d4b98030a330b3c630063d3209c51cb46d0062f6a7c8eea00d9bfc56619401865385a9c12b6175b0b1d82c1c6971b801baff97ffbb0031fdb051d8256c39b615c70ad38269c7d41b0019cac8796c16b6) (ReplayFast.packedGroup 6 0x15a50552b27443b0a0b8505048294c3e5a88310f8e822743d86087f51088c0242b1a15dec418c30042ada1fff5be8bff442c520af71804bbf4414edffd18fffa9345fda2bed177e8c563497be1db50f36bdf46156a5bb2dbe8c300411e216410f208754416a2b3d0c3e8c300411e215c969e8859043c821d5105a885f5c3c6eb3d1d82885dc3a7a31f710ab68324c3ffeacd17c688762548a20a090ec282a9593a291d10f8e822741586087f51088f1643d1a158d04d3828fc2bbe1cdb05d8824c414761770e4e8c55b419261fff058e85c751ea191d18fffb9b4549a2f6d15f68bfb46abfea210df68c30042ada14e50b7287e04143a55030a8f7db462b1a1ecd25efaad8412d9e6d18600855b411261fff0614828a42c520af75d2885adcc3fe1f450ff4822dc14a6c36116638773412b608770b138329c2f6a1f135eb082d0b59a31fff6268ad345d08294d0da68c7ffc187209beca68c7ffc1872a4d18acfa904389a31fff061c821fbf1a308f10ab68324da1a20ac31e2c8329d2802095b06229b23ba1a30c010ab6b7d44105216290a7b8310548a2b150efa8c55b419261fff63a882c751ea30b7d0bbe826fd44221e430ac6bfe44124dc751cea885594148a0c450600823c42a12163b049d874ec12b6175b0e6d8329c178e1fa70f898ff9c157216b90520ac5433aa31fff0a8382c1c12b6175b0ad385a9c40d29d6144288567c3a3e151f0b46a660497beab60cca8c7ffc3b6e156f0ef788e252421f1518ac68737b62a30c936328858ec3c761d3b04ad8756c39b61fdb0a838329c2fb61fa70ab285c4c3e2620690fa987ae439c60a710bb87194611e215090622b494374a31db1592885fec12b61fdb0a838329df0a21770d928c76c43af1d25184788324c2a120c3104dc827ec2bf6095b0ead82f6c2b4e083b0553881a42ee217130f89829c43e463f48d228c29143e4694011e2c7e1462aca1eb90f8976146176a26f6cc28c7b8d4fc1e8518a6587b2c14720c78c428c571c2b4e3fe6d828c7f6c1476095b0e6d8571c2b4e09a71ff37fe462eb616df0b53a75833f23156d064982b0c78b2364d06537de4672ce156d0f5e85ef41539e7918fff854e43df21e850494b94443c7a3ac704f4825cc3f16084b0b258d92412960b4b0bb5853ac2dd61d9b0639859cc16e61d450512821cc13d616cb049585c6c1956a291043f820dc15ee1def0acf85cfc137e0c7f0f0287ffc3d2abae15b88852d4156a16b50ae49200c151a1e8d041faba442bb2270d3bc7a3a435d231fff3e528773b1d231fff17ee855946a0628bd04ad8c5643fb6155b0fad8756c11b61ffb0f7d967fc3f5e2d490ee787fa4132209190f708314345231e955d70853f58622b7110a5a82ad42d6a6e873ed59bb1cd38e0c39054687a342b1ad091062f854dc2cfe1f5f0b1f8777c2b92bba15848826443b06698ed848df2943f9dd0918600855b43c0a1fb36f888739415ca439f366177c47ee229f118600823c43aa20b510f1ba7383ee2369b934bc6dc463ee20893498887a342b1aad112911859b42a660a4904568294c29a60afd0a5c87fb45a2a1515052a64c4697be82812911825b386230c010ab6830a417ee1fb3061c8c5556a21ad11c57087bf42dfa092317646d446116e2d490462963fbca231fff63088275c16ee089f0e9f85cfc397e16bf0fd9878143d2a8ac12cbe825cc12960b4b05158766c18720aa5510882a343d1a158d0befab1042f6a1e5f457082ebc3dc6315912b385c4b8c2308f1064987ffd84221f0504428595c3b6e156f0ef78287c3f66d211861c9f30324231f6f0ac6a88478ec27d30e108c7ffd5022087f041b82bdc2b3e09bf063f878143d2a8ac12cbe825cc2dd6784d5208c7ffc5a1e1edf0ac6882f5cb0214b5055a9200b5023156d580885c75e0231db537436c04787c2cae10afb82fdc3f661e050f4aa2b04b2fa09730e858252c16960a2b0b758766c1872bae10a7e876d58fc1a7e1f5b0917fb8fc30b430f138549c3ab608db0b0385c1d27c20a8d0f46856343cee3d21053b64f8697be45a36db0879b387c30c010ab68539415ca16e50fcf8287418be1fb30f02876d51582597d04b98252c16960a2b061c85724154a1d455d70853f416861e2704938549c3ab6175b046d8581c170e0b4704e385c9c2d4e17070ab2b5b84151a164d25ef9ef1413aa1e1eeb70c324c3e260bd30aa285e8c146232290f7a6eb8650de23810ff482e64fa7e7ca4e570c76d599c18ae184498b5243e8ae0e0e970c7dc42ee2087105d887ec43cc20a6f2def85d14a7899ce18e6b857257f421770e670c55b4192684e1056185b0c3c6e167f0fd995984ecc184e18600823c52c021d510a9b87ecc3c0a1e954560a9d84151a158d2a9f8235bc1c31fe979808294b81c30c930f2d82d6c12b6175b0b1382e9c4ad1af618649821c5eec18f6184e88d653eec32c890bb887d4c3c8aafa0f3b0c56d4887da761b530b1d86296a0ab50b5a9379376c328c9064976d86156a600ecdb0c2de5d6c32cd90b896ad863b6a8140e5b0c23c41926097b0b1385a643a860a110ac18d06386c30c930bbd8569ce6fdbd6184e1853f42ba59d618551830143e25ad618e7e8574b9ac315cd1a2063586139a14d3046a6d58611260c630b31b958614a615c30ff671586a5de0892c2b0c324c3f7209b904d18bb341271e9618449825b440221e6cc4b0c76f42c861f83062182af47c59e1618a5a87d842ec21fff4d308232429920ca5059287c943f5a86610f0b87f5c39ee0a8f3c6b82e843b423c80c330c2ad42d6a15a15c30769862b42e240cd30c56843ffe270d055a85ad5c4c20a8f063f82e34fb9de261dc3082e342f2a093705df829fc183e0abf042f8745c3bee098f0bdf87d7c5fba7c8f263d87d3c14de09d9057cbf48370c37dcf06479ce7b30c30c010f5d855ec2b321e990fe0856a360c30931055182c4c3b721ee3049c7018616260a3b0e6d8269b7f431fdb6c008256c2b8e66fed7d0c300411e20a310f18854243d8a15650a838256c3cb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56510fba891c458c20c6aeaa4f152414a20c570b6ba18038a931e050bb0a0923f293d601049085603b2931fff0f59891c413360b9b0639855cc165609ab0e758286c3d5608550636b980416aa47fb0f4e857f43bc214d4e724f6a044b1e16b30acd82e6c2ce615730bd5825ac2a361eab0fb887ffc122a092d16cb831b43aaa31711cf0830d4171217110a8682b74190582498ad0a6123f89308010fb88224c2e820b410e7a85b5429a6099d23708294c3fda8f610b818558c45260a08fc24d777c1001b8498f398873d250198498ac6afe24182e15770a7785c7c2a7e1f0f15279f4c4114a1db54940b7e24dd8dbf89d7c4b1e23bf1329cf4ca067e272d027fc550c06be2610020b650bb28579c2cde0c9f0f078bf84114a7d30e3c4c20043ee28b890640853842dc20b6704f38285ccf7d8b89e9c48241414ae8600e9c4f0e2417ae1eef2f50ad203871308f17cc4878243e2e0a974f889f4c42b9208a504ec87b64837e1e970acb8760c3b6a0991259985d5bf313fc0943006e6263ffe0c390fec82a3bd31308f10be29eabc2a920b34f8c4c324c2aaa0a870b4387a1c12b6175b046d8569c124e1ea7120b67a263ad2f688f744f22042eb1ae898ab282de454d21506fb44c30042ada1fff73c88c1255e1208290614858a4112e1db705bb853dc15ee15f70e5b82fddbce21e95764482a342c9a0c4d25ef829dc3cee08770bdab07c3d913fb710b9282be42d6e90890f1eb43c42b920c390f3b8be2410e21f790bfd8256c3fb61507065385dc416260c310f5c92d1c6ccd9089df84bbc243cee0a770b46ac3c53301bf09cc2885a94134a3d56f784c24c4ec7daf098ab68324c3ffedef1728487c74158616c30ea982d4c3c6e087f065787ecd96121e4d043ea7e439613a30925ef85d7c2f6aa77134dca07c5c141a3098546856343d1afb7105898577c147e0af906538269c12620c6f04ad8736c10e23456f284c7ffd041208370ef78567c2e7e09bf0f979e1343d2a1fff0ae4b58256c124bdf53b88757d68826bc117ee89c35cb021e3d263da86043f5e083f057c83135f6e1b6098fffa9823ac131fff0ae4b88254c130a8d0ac687a35f6e2d9f10f6f820fc15f209310551a3cc43f5e0c450f71b0185d161e2098fff92f7c136a1d5ec104c7ecd5811fc0984788324c3e0a08850b2bb484358131db504788324d4812b4098f82822142cae156f690869026dd0e156d65f8821f4397a15bd7bf882a742b8e095b0fed85aec13f666390600823c43aa20b510ba882e04172e09a90ae482ee42a261770e7f8c24c415461fb8fbf8c755c2c5e15c95f68859d42b1a91f125efa9dc4189a6bc11527bedc42c4a78c0e5f8c30042adac9f16af88539439ca1d57044f858bc2b920c395f68918fdf6e2158d0b928589497bea77115279e303abe31e957f78a17c43a5e70bf78a8617c62b1a1e8d4f88b67c666ae092f046f89a64fafdc9f18546879342c9a0c4d7f78a47c62a3e1d1f25efb07c74ee281f1b5e0a6603fde36a6125efa9dc3bde31fff062f85afc155e0c7f050f85efc2a6e167f0f4aacbc4151a4bdf0faf830e42f6a42e90f1ea9dc4d7822a4f7f5082be48dd5b2f1fdb885c9415f20a6f0ae4830e529e2b4f16078873ac2dd60c7304b9821cc13d61f2b6c786d3c61216a4f10e85653c613361d9b5278c31cc12e60b2b0f39877adb1e32b976878858fdeee21ddf0ac6a0a0561e34bdf5078743c63d1a4bdf50c0a83c6296aa770e078eddc42c7e2fdd2568bddc43bbe158d25ef87d7c4e1a4c7afbb8c24c58ee1b7718f469860497be1db553b8c2ad4fb8dc7718438bbd042ee1fb71c560965f412e61d0b064587a2c12960b4b051585dac29d616eb0ecd8316d6ae1c3718fb88224c97bef0b1055287614170a0a09052987cb5a1621e6cdab8c7ffd5ce2de7174b8821fc106e1def0acf85cfc137e784d063f7a5c63f660c5f0b5f82abc143e17bf0a9b859fd3662a8710eef87a34126299c10b1f779c63ffe0af70fd982fdb5ce30c010ab687ffdbc621e3d7038820a42c5208970edb82ddc29ee0af70afb872dc17ee15c969388563497be1db56798749c611e20c93053b82a8c12620bb904fd857ec17f6095b0ead8736c2c7615a7041d82a9c118e17710589aa1c43d1a1e7705868538c176209f518d487d4b50e34bdf7858876d4154af7d10ec282e145a19e07184788324c3ffed7b151d887c14110a156f04f7877bc103e0a1f337f830e442cdd7b184788324c3ffe174d04668227c3a7e173f0e5f85afc3a5e9b31337f8737c2b8e0aa304988256c3a8e09f4d1d8c30043ffe8db10f2085f5c106e15374f8887a358ec29680c6d8c7ffd8b620aaf0f9785cbc2c5e0caf3aff716c61802156d0fffbbac429ca1ce5057287a7c2b3e1f9f050e8547418be0c390ae4afb442b1a4bdf0eda8787defa2da8158d07bac62ada0c930fffa2ac4158616c30f618307410fe167f0589a6cc4154e15df0ead824c43d7615fb0f309561b15631fff6958bc044137dd2b1864987ffd8e620c7f0ae4afcc43dbe09310551a3cc42d0a0a45062282a95e1621e8d041fba2c43fb60a3b04ad8736c2b4e09a70fa98538c1625e8b18bb887e843cc20bb12def7c2c697be90b16858c52d5efa190b18fb88224cc302258f0f36854cce0e1bf318fff8563497be1d5f04dab3cc7efa25c40c798c24c4154637dd0ab6827ec3f72095d731871cc736620c390ae49d7fd56621ddecd98c56358ec25c40d598c7dc4112616750498b84c43d1a598717eeb44c5c2c215650ea282a943b0a0b8505048294c3b121f2d0619859b4399a0bcd0faa8a2f412b60adb059d85aec144e1fa10f308c564b7becd010ac4b2404b17dd1318b42a04c41549e131a5efb1d84c302c820c098c7a342c7eef416970778c63ffea63105fb8317c2d7e0c7f050f85efc2a6e167f4b00798c63cc254fcd318c7ffd32a28a310f9785cbc172e1d2f0e5b858bc195efed0c518c7ffd84620b77044f85cfce17ef1515108708c63ee2156d04498324c3ffe87d10ea285a94134a) (ReplayFast.packedGroup 6 0xdd198ab2b8465d311ed198ae4b34635a331e4d78c4734663d1a8f695c8c8787b6a331e3d043e878142b928f690f0fb0ba53232b919f180be1255f5199198546856343d1a151f0e8f8568584329e190b176446678c21f8af08cc23c43db61d070ab282d642b8a2d8106286786715d2ca190f6c82b3c3b0609910b9a8311c148e094704ad8756c39b615070b13878ec3b4e1cfb122c8550b9433fc1904cd8766c18e609730fc5879cc3bd66c7ee10cc2a8c108a96e8fe0cc23c41926247143f4affa414061f530ad38769c174e17a70fd38256c3ab6175b046d8736c2d76097b04fd8329c148e16fb0f3d874edced21d350b9a856a43a921d9104c88e15c2a11bfe98aa18589c3c4e152704ad8756c11b6163b0ad38259c18ce170738bfb97a4159d87e98bc18760c159ee5e90ad38769c174e17a704ad8756c2eb608db0b5d825ec13f60ca70ffd85bec3cf6e7690f1c830642c5ed1690f7c85a142d4a61ff22ff826bbcbd30893064987d4c11a617230f228294c298a96e90b1787be4fefe09855f748256c2a0e0ca704338559495fef20151746fba618f61e0706238306530c21d5b0e8382a9c2aca4aff74c465ba6126215f50ea382d1c118e095b0ead8736c15f61d07055382fecf6fd8ae984c18538c195a32a90b86889642c8da2e9b67f826bb85d31f7104498313c13b2c7697c24821cc14e61e737180831cc2ce609730ac687a34172a082b04d5873ac11d61d0b0ecdafb4448e2162f5714a8da42cda0a490a99822b4b97e0a52e074c27658ed180e98a5a87a542d6a1e1f061c8572467121d6947b4df23c189eb76984ec856858ed19769f808a9da3ced30845583069da63ec2fd68e3b4c28653d118769840082d0526d1bb6984008224c3ffe0b410ba087d042daa1cf50ace8df83a6d3273905aa64da63e8214d4f1b4c24a41231a3698fb88224c2b9a2518feb4c23c56752fe690546830e5aad21e09048487a343c0a9f10eab4c781411e20c933cbc855b41926e969056185b0cacc20b12f4b4d57fc39be1e8d0bef9d7fcae7e3158e8b4da5fc2b3191698f228591542d31f53347f8542302d3168530ff7f9a7a4d28e68df34c79cdbcd309734f34c766d4d91ee69851bab9a6192ece69841c93efb1cd30c395d348275c397e1f0f063e858158cd31db55620619a6296a16b539cf6e9a63c0aea694d34c5d842c1dea698bb087a3c152e1d0f0b269d7fcba7dd2698eb4af1a417ae1eef0a9f856fdf8d3f3a9056f6f1a718d20905052b853bc2fdecc69f9d485dbb18d3c86904a68305c2dae15770b8f852fdb0d21db54514abea4dd8dd869fc24a28a5c6021db53763721a720d21f1704db87bdde7520c76c834eaea4d38eb7a9061cafea300d3e3017c247fea7e7521f56dfd4da6e44e1a4501331cb50035f534bdf14e782294572eb540dbd4c294416ce15570f6b858dc11ae15a10f02859353e229f8904529af03575314b534e3830e50cc1f3a98f0291bfb6753156d0649a46a42e860ac30b618754c2a2e0a370f1b87bdc2fde0b9f045f856fc2b1a15a152d4756a618fa160531d78744b4b5399a90f47831f42c0a1d131a068329b33531d69626887814acc21d130f1ea9ca4114ad128c8d4fb8a43c7a0c7d337f82f1c2f8e175b0e6d824ec29b68ea9052b8c5631d53c6a90b1b8c5636d5314b56b54c5ad5028196a984f28e1bc57420954e354e8aa4129a0c170b6b855dc2e3e153f0f87856352552a7290b92b4aa6114a8ac0c954fe1251452b848d154ff2a414a23158c154c52d50951fca9840087dc5715214e10b708202416ce09e7050b85634187215a17c54852d42d6a84a9855aae183f153e3c926df6e2a731520bd718ac662a7c6520ad904528749561521ed718ac6c2a62b1af1295194827642b420801539482f242f921f1704db85cdc2dd223d50625825cc2dd61db5105e9c5cc3f6da729cf14b4ca43b6a7dcf5c24bcb25050209eb0ef5831cc12e61ceb0e859f103a65316b504f2b3f23c653c3295194c2a5c62b1c3298ac6af4a43dae6638de94c7814187208017894ac4a4179217c90f8b826dc2b420ae90fc58312c18e6097304858266c2dd62471105e87edc3d6ab8294d987c4a62aae3158d894c5685a253080125efa78a43b6a8f495c24bcb24d7829f896420678a6156a2a4ef714c30e59c51ae298f7c9cbb39c53e2c90546a90a4129a0c170b6b855dc29de171f0a9f852fc189a17df4514856842ec2bfc90f87628a6296a16b537636c8a6122aefc9062a648a611e20c930f2d82d6c12b6175b04bd8541c1276167b05d3855942d8a1ec504e2830642a12f4810fa9690a7d05214b50b5a82ad53e91b8298f7cb60a615f2466acc14c90248f9de829fcc48294416ce1f17052b8555c3dae0bd70b1b85684189a1cd71cc4aff263ad260910452a7e23df930acd04f2b37239f93f2c914e78e35bef930ad704bb82c7c3e7e350f0b87873ac2dd60c7304b9821cc13d61f2b64646af263ffe1e9d0ff68fc642979b3c9858c82464173a09fcf1e4c2b3413ca14d504d5856ac18e6167304cd82bac48e220bce6e4c200411261fff1a4b824b4122a1ceb0575a120410aa0c730b3982eac3cd6091b0f8d8266c111615ab053585c6c10b624717e24856043c4216210a86828d4146608dd06418294c3fda1763061187a74168a3a7135fd69b2648e29680e364c20043e161ceb4740831b43d6615256ca4be5248ff58ac9e96482003e5930b2b199488383a5930b650bb283153c5931f710449a8324129a154d0ea68205c15ae1ed704bb873bc163e1e3f0f9f85635e1920c6d0e7585bac18e609730439827ac3e56c8c9580085c3b9193220f7c24a0a03e19314b50b5a82ad42cbe77bf57a4683276e9214b50ac685ad4156a6ec74fa4da71d9e92af498ad0a3d239e931d6939cf63d26fb9e160f5c306dd261126d5490ef682fb43e8614c30fc98245c186e16370ff7852fc2b1ab0010b47a8d2496a2f849043997a858691a34984529418386930b5f0639831ac70ddbd4985668279413563da8f6a4c2b3413ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d77047b827dc14eef4f912c4aade599f208773f6fa22042e2615a117c4b03a43e6e68cf40b4912fb99f3d3290b5aa01a3e9f3877912c46d3e7f0922a4eea7ce63e509f2e77905fab85e5c6f184f9dc7c82fd5fcf1b8f9e3bc9b4fdaef198f98f46856343cee8479053b623e7fcf21e76f87cf7de528f1b0f98436873ac5edee0f98639821cdf091c0f984498214c18a62160dfbcc8585bef3090b0e85831cc12e61f8b0595879cc3bd6d178ebbcf1de5e752e7798f468563411bdc7798f468747b0ef30b2510b0bade5b6f31d0b4dbccaf35f091eb798f9294bdb56f31ef9057c872dd7e1216b6d9bcc52d42d6a799f043b78de7c3320b250f92831341802156d5c008759429ca1ce50ef38255c176e169f0bcf8547d28f2090b0e85831cc12e61f8b0595879cc3bd6338958bc821f43f6aad18d8bcc5635a2f3f8495b548887bc2f30c010b2087904189a9f10ff3cc30042f1a847970cc87d24164a1f255b3c879053e21b679fd3c8ce2462b214db1d888736c2f8e66fefd3ced1e5d4f2aa7904abbcea3d4f31de779d46a9e7a8f2090b0e85831cc12e61f8b0f39877ade752c2798600855b429ca16e505db85a7c2f3ea3b9523c858bd84320c4eda3cc7595e751d479a37fa51e63cde1f1f10b0691e63ce6f8492cbe611e61802156d04a08772410520c290514858a43ece1717044b856dc2f6e1d77047b827dc18821d1d61dc87d24164a1f2510b08242c3a160c7304b987e2c3ce61deb12c4a8ee5f0922b9765dc872dc758e16a55a1c87cdb9773a3b97c248ae5c396e3ac70f9b82115d171a3b9fc2492cfb8773ffd90f1e821f418fa0b375bb487cdd1e7215c90649ba2e42d0a08450f22872dc3df2e2b94b5c87d4dd372095b04b395bfbd3731fdb0a838329c10ce94b9045ba7ae43c761d5b0ffd917fc2d6e61ff05a2b7ae67792f848cf5cfc5642b4216c7695495fe439b616b70603917fb2d7315a70ed387e9c12b61d5b0e6d856842db6097b0a8387dec3ff61d3b22ff8c1542d6e61ff045b78ae63db208b761b08256c2db6097b0a838219d29721da70fd38756c39b61f7b0e9d8c15329730c930fa98dd1c3ef614fb0ead8236c3c761d6738bf7a2e611e20c930ab2a50042a0e1d0705838256c3ab6175b0b1d8531c2b4e157b061d87a642d320a030508a85a31e7308f10ea285a942b4acd390f6c822dc2b8a1dc5799c8569c3f4e095b0e6d825ec3a762d810b4c7cce619261f53050187a6412f6157b0ebd8256c3ab608db0b1d8259c3a0e166738bf734e768721cb70f7c823c42b42c63904ad825ec6b921e990b4c8290c2f060a03050887644ed1e08b73fbf856151c721da70bd387e9c3ab608db0e6d8321c148e15870e9d85d553a021508c71cc224c192681010fa985adc18669119367f718e62c7617fb0f038569c12ce677f0fb88224c2d6e6cff36ffbb5643f1609850ac285cec3e760c730ead8736c1216099b0e838799c14120a5338bf9f3fb68730aa30498b3fc413f615fb0efd8256c3ab6175b0b1d8781c2b4e0967041d8741c154e0a670bb89c5fc16264aff05d88538c2f89ffd99e90a5364187208f105f482cdda9b28cd90e5b87be5b93215a16954bb7643db208b7494ca46043e2615a70ed387e9c2e46095b0ead8736c12f61f7b0e9dbf7642d4a164577447f76779b216990ae28214596c1edd9ed6caf36411e20c9374ec8256c2c7615a748c082a9c3ab6157b0b4c87a6414220a0310cb7a7663ee208f104bd8329c2d3291810b898284410a21da70fd38be243a861d5b0e6d874ec2a12e1190ec4822dcc3fe0ba904c2931fc1412090b0e85831cc12e61f8b343f76b6611e216850b528591559b257f9045ba4a6523021da70fd38756c39b61f7b0e9dbba2379b394010ab2a46046d421506d66ccbe2536c216b6c66cc2a8d3ac20845271f753676ed21f36ca6cc5eed1532087ad26cc7ffdc3321e170feb873dc133e159f70acba6643c0a08f1064987ffc3d1a083f722c857245fba598705478cd5c3c7a15a118acb03a43cb6155b05ad87d6c3a9e095b0ead85d6c11b61fdb059d8329c3ff61cc7049d82e9c3df6e7690f97abd843df21faf78ac855943a8aed590f6c8773dbab31dc50ae2ba563dab31f7104788224c19266cff36ff87e2c2b0a098506398242c13360a090529876241866e9598a8487d4c1422082d2dcf7c56611e2916906497456614a60b896600785663ffe1e05422cb9164151e15c919abb496415b20ba505ecad1051e621d4f7c2487cbc3d0a08730539879cc3df23bc90639859cc12e60a250e75823ac3a161d9b4858749662b421fff57d48757c136a26fd60748753c3c2237dd762cc23c42db60b3b062887a442a120a310b228ada3c8b3ae014bc0be6642ad984598a5a856843ffe17610fb0b5aa4151da8598fff87b7c3c0a1fff0ac6b5e64107e15a10fff87a5500b3bf997fccc5d84151dbf998fffb4ca53c521d5f04da9f73d70929f890452b6663af331fff48cc85685db320a8f6994a78a43abe09b52b30998e44e1a7dcf1f50ae125e5921e3d4140827ac3bd60c7304b9873ac3a161d9b123897103db33156d1cac8796c16b614db04ad85d6c39b60ca705d385f1c7d42f99984de87ef41539d999fc249af053f11e999856c87ffc2b42b98963b482f643a9dd199928b855b32333f791164c786661802156d0fd9a5da43aca14e50e7282b942dca1de704ab8755c176e1e6f0ab787c7c113e169f0f4f85e7c3f3e1f81050ea03a418721db57a4c72a6618d21fecc54cc256c11b615a70f53a460325330ca7055385a9c12b61d5b0bad858edbe01dc998ad285e94544294010e9d89da52301f499f84c8ce23693382814ca08315448e20b1504cd82e6d57920c730ab9826ac39d61eab444c722662e2a35b8c44cc2795cc01f0998eb4ad4643c0aad19768c8747c189a15c904788324d1ed21e1f6174856855f52158d0a8f8f484fc7e0b430501a820412b616db0a838329c2e269181059987b8c3b4e1fa70ead8736c120e0a470e9db74642c8a0a990a8487a4418a1) (ReplayFast.packedGroup 6 0x8670a5d82eec3ef61ffb049d82e9c3df623015592b03a5cb8af8450ac68777d114a1fcf0f6cb829415f2c8450537b2296108a9228c452e33146a02084557b0b53152989e0a5c300878f58e4a8cc5101ea48a43f9e1d45053782ea5dab21ee9055787e2c12620c730bb8874c5d0a1c7258b42821155ec20a6f6a6295fe46a021fced592c2c943e4a21613a13b871412161d0b0ac6831cc12e61ddf0fc5879cc3bd64b3f15cb82abc13d2084512f4824c43c528560ca92c7ffc10fe159f041f83135ac4a0b250f928858412161d0b2cc3831cc12e615a10fb087e2c16561e730ef5a8ee4572ed1790ac6a91e43e5e09e90f6f8753c108a1e2967f875896f09ac044cb12c23c43ffe8a250f04824242fae08370a9b8735c152e1fb30b02b85e3144b1fff6612876dc16ee14f7057b857dc3cee0bf76f3882cdc18fa08390f0283135fc09cc258fffba09410fe1def0acf85cfc137e0c7f041f82a3c3c0a0c4d76cca6097ec02778ef412ce39573129a69601287a7c3f3e0c5f0e8f878143f668fc4e012fff15004b176106477ff17bf8a167f4d8077f163c0a1fb30bb087a3c161e8fc5ff3cb8de3ef8be1990b5f6df17c332083904c765f177b8a3388f3e2c9b941125a7c58fc69b6bc1426161359e287e8d450a1d4704d78256c10e214c704466cf161426161362b08270c2c5e09310afa60f163b864edefee2cb41d0389bdc584498742c2e16097305b9b5e14b07ef1050bcd8ab93ab8b17c712c0657163ad22588f2e2c75a58309a5c585dd87ded0b8bd4c57ce2c760cd899b9c5f1e4b4da58d9199c584858742c18e60973044d877acdb5e0a135ab08584bc38bdb455c8c687163ad2f14160c2607164b02c140ff62c266c2f360c7305b9873ac2e1621611a3c63b16171aeac4fb62c242c3a16170b0639825cc16e6089b0ef585e6cdb5e161351428284bd58b16b50ad0b4b1442c2b541109c9b6bba58b090b0e85831cc12e60b2b0f39877ac4b726daf758067316126225e90b52ba9150ac18cc584788324dbab21564ea62faa142ad994c584788324c8fbea8c50bc8879142c8a1f530a8482ec44d41a8c584788324c2aca1dc50ae287d4d81c21509050189835a33224f0ffa2c224c159a844510b08242c3a16170b0639825cc16e61ceb2c1fb5e15e20a179b04368770c2c6637b0eda2c7c957ef19b45845ea0d1418e60b2b044d8255410aa16137c2482e8450f217c3450060d1610e61fab0fb5827adf0922a711917a5aa412aa086d105e85f0cbce208ad0f9287fb42a2a3796fca2c224c2d6a0acd04f2959443eea0b250635829ac18e616730fb5827ac3e36099b0b9582bac19366daf7f20821b4142608550b19822b42a2a1f62eb22d623c11360c9b0639859cc3d9609eb04cd8216d550a0a78f522c55b58ee209a9049c82d743b71b2458fc5873a3a48b090b0e85831cc12e61f8b0f39bf1163bd6a3b8de22c23c4192616a5052283114a08dcc45844da0d041535f445852f82e35a88b08bd68226511665628a40f222c28142ff20c0ee222c7ffdff3184458ec6b0c13f08b1f4f0b2782e35c9099845e4228203c13f2098ee422c77e43df20aaef822f86642f7db045cf149fbc3a08b8e417c24a9ca3c08b0b8d061cb3e13808ba4d9542c60117c332167effc2c7f441171bf858f9ca31042c259f8585fbb79c43c0a98f8e7c2fde143b6a9784fbc2c5c94114a9184ebc2c77ad8a0997858feaaee13cf0b1fc305e1b1e16112616630631894eb770b1e9560c2821dc2b92f3850ff1877e4c7bdf38585fbb79c43c0ad5855cc285c943df20af93a2985adcb28e0c3125a39291d5d1215a117c49f73d3f11d585cf14b3be4156af849053b879cdbcd288f8dcc2dfb7d230a84050f3bbf9e4189af6f9053bac6163c7ad1858ad0a9ca3230b0a250a92b7ae51581c1858faab6a14156609b3774285ad50909ee85840087dc43ffeac850b5aae4642ca2155104ab85b5c3bae1fd7049bbb52520d1da858b5ab0a13350b15a10b747aa16187a1568d542c224d8ac21e63053187fb414a609cd0ac2ab583450b8305044970a17390a84857242af217090aac855c8c672163ffe8c850feb6b2163ffed1050f0b63217090ae48570ccb4414126eb918f242c77e4117a38795c42612163ece17175c8c6e217310a15a11d8a6621610021f715c8c879442aa209570580abc15fe0a15a1165c93afc5276218eff82c5684597228e50f2a98d043fd9af0596bca6c142cc61fed0af282154101a1e6d0e7585bac18e6097304cdad584b07d9b0584498284c11360a9b0639825cc3cd6099b0b758783458f2096ce182c2b357a0983058f318298dcac1bd0584b6873ac2dd60c7304b9827ac153631096ca06d41639d616eb0639825cc13d6c505854d8c4241425f90584cd8766c18e60973044d877ade20a310923577c4163bd6ca412c1f74417c3321d16c882c2ad42d6aa1058ad09f73b820be961050960416d75e08e6ff02c7f8c3b6ad4f90fb0bdfe41802156d0649ac0143b9208290614858a43ece17170adb85edc3aee08f704fb87475de121cb7447c82fd5a80a0b3705f485eec3f76087b04ad85d6c11b61f270ad38249c3d4ebb610ea185c4c166617e2ea02c75a50ef21ef9420282295d0098405f402b60142d6a7edeec02e7e2536f29e68f402f20157cd2d998e402c5ad4156a15a13ed56c0161802e199059287c95000a1e41369f60016a17e1d650ef38255c176e169f0bcfa51e5bef23388fbfcfdbe5d3f2e199046485324164a1f256dfc8e62467128600edfcc7dc43ad2a3f9052882d9c3e2e0a570aab87b5c17ae16375efc68fe7fbf2ddf90ef3a1803fbf3095743006f7e7bef20a08eefcf97e42f3eb9f8f6fcc5a7c15bec0f919fb8242c12be0c730b5aaf523cbf315a12ef3ae7e43aca169f787c6e7e68a02315914f08750bd3f31dc90fb385c5c2b6e17b70ebb823dc13ee1e77053b896243ad28779667cb3be4fdbe15a13ee3a07c39df30ab55c24ad3e3edf30c010ab682fd5c2f2e3790ee4828a42c521f670b8b856dc2f6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfd57bea600d7bfaaffd58efcaff562ec21d36efeac30e51602efd5845ea6a135fab1517051ba3b131fab3ddb73b07df563ee21fff0f4aacf543fe2080905b387d9c13ce1de7060b8585c3c2e09170a8bb97159cd208e6d9eac7dc411261fff7baab835521aa1df9045eb9b542a0a1d05042b8295c3cde14ef0b77857bc17de8394caeac21cc3ae60c7305b982cac113617eb5bca8284b33ab2fdd18ac879843f421e5b0aad82d6c3eb6095b0ead85d6c11b61fdb059d85aec12f608670a5d82eec3ef61ffb049d82e9c3df62301445279b5610020893786a87d0c29861cc30bc9830dc2eda1ced1afa996846dda089b064d82a6c2d361e9b0639859cc12e6157305b9821cc2fe6158b0b6585bac11561e0b7c24825b475ea09550f2a857343bca15810fe887c84f34216e90f1282764641df0d5e14282b5db32a350ec86afbd5501a9e0d58adb875dc13ee8484c06ac7ffc3f7e1fd70af782cfd7909ef55c40aa3595c3320c1f72e27dd563ffe885563aaa5d562b6e15ef70cc8307b8eab1fff4caa85c5c3b6e1d7705bb853dc15ee09f70afb82fdc166ede714b12884e5c602fec54f348d1e418fa08390b028f9e412e61ceb0575bf8142cd6156b0639859cc155616f30ad58586d94aa164d053b665563ffe89550acfb866418bd89558fffa11543f7e087f0feb820dc3bde0b3f0b9f826fc18fe0a8f4b12884e5c602fec54f348d1e47cf209730e7582bac2cd6156b0639859cc155616f30ad58586d28aaca5584008224c159a09e55914ad26416aa24b95ce2a1da5262a15810f7e85bf43bc21e210b8a91fec14a61fed0ab18543328ab1fff0f6f85935304ac044c22ae0115c332f0455be28263c2a6e16bf050f93efb10ab1fff7fca829442e2e0c5704ab85b5c3baeee690feb7fe57df2a15b70ebb827dd1d89ef958fffa9e543f7e15ef059fa3b136f2b1663040687fb42bca0854d3cae1e558f2b17610b4761e57b72a16ef049fa3b13b72bb98945caace543cde1f1f756262e562fde08bf47626ce57c72a8ec549cac5d842e1de39584828295c29deab00c1cac77e4117a1db56cca879b43c5a15a118ac8abdc2ab60b5b0f6c8756c2eb608cf05238261c13221d8318377665639d60c730439827adf09231f8c4cac7ffda82a96155c4a859f43d7e15bf0fefa6e941366098d0b5aa7a563ee24fbf43008223c3c7a1df94e4a85735952a0c730595873ac11361e6d0509874b4101a0a096dbc87953952b08010fb8821cc1216f8490504874b43cda16eb04b987cac3caac89904aa672561002096d0e7582bac2dd60c730b39825cc10e615ab0f95be1247b52c8990f2a6e257d62a0ab304d9828942a4a17250452a87943ffe1fbf043f826fc107e0c7f12388ef25808a099b0bcd82a342c9a1e4d0b5a831cc16e629cf72e287b7c16561ceb0b8582b3413cace494d8af1b256931eb158fffa94543f7e083f0b5a87a357232ff98c98ac20043ee208930fff82b3413cab2295a4cae7144972bb6905f085604161217150e7a82154133a37e0d28afe4543b7e8ec578227e457122a8d654022b86642c7e1e8d50e2a6c03122b1fe3688a85d0d1d89d115f08ab3c051d89e1158fb8875a51d8a0c3f04c6a090411360a9b0639825cc121616eb0b5a879b59ac2096ccb0ac7dc411261fff0aa687534169a1e3f049f82cfc3e7e08bf05efa2054131a09b3053682bac2dd6167304b9856ac9f7e170f0efcad414b07e16631356856742f3a16b5046a750563ee208930fff82fd5002a154d0ea6824fc167e08bf440a826cde02ab700c40af8664157df0158ff185ad4171a166d7880b83e439d5c0158fdabf713002b08930fffb6d95f3ca167d0f3e825f42afa1d7d0f5f856fc139e9ba504d9a11942ec2088f0f6c877e42d6a0b8d045e8ee0c15be15a118ac8796c2ab60b5b0fad8256c3ab6175b046dbbd042a0e1ffb049d82e9c3df633bb72f285ebc2ff295e5e452abd83cbcb0ba9169787ba4482a174afcf2c7ffd63ca1fbf04dfba69418fe1e050bb0a5494151db1e5ef72826cc2e4a08a550f2f86651aca80450bdfa46153601dee58449aab943e86176d0e7682f3d1aca17610ff185a3c3db21df90b5a82e350482089b0639821cdf0927860d572fa695144ae1990fe7a01143ad21ed90bdfbba9439f21ea50bfc8c12414de0b4505d48224c3d2a16b570e2aa695fecaf8490fca821cc14e61e730eb98ef2418e6167304b982dcc2b0a1f8b0fa58252c3b3617eb0e7485fa414a6172934437fd963ee257f90ac2826141412b765063987e2da2826cfedbb2c7dc411261e4b0ba587b2c133632890bf4b456418b1db65844987ffdb8caeba50ba187d0c118614c30e61876fc2eda1ced0fdfa35941366ad65054687e34cb4209ded6b2c5d85eaca168ec6b2f866414fdf5658efc8568462b21e610fd08796c2ab60b5b0fad8256c3ab6175b046d85ad4171a65a1045e87f6c167616bb04bd8541c10ce14bb05dd87dec3ff6093b05d387bec6dda081304ef88c0411360c9b054d85a6d114a0c730b39825cc2ae617f90402821cc2fe616cb0b75822ac10de08af04b68255467ce15cd0ef287895ff09dc65844987ffc2cfa1e7d0abe87afc2b7e9ba504d9a119588caa4658bb08223b88cb1d696c3261196151a1f8d13c182b7bb0cb31590f3087e843cb6155b05ad87d6c12b61d5b0bad8236c2d6a0b8d0fed82cec2d76097b0a838589c10ce14bb05dd87dec3ff6093b05d387bec77062301056fa22943d4a17f96cd266e97c3320bbef5d2c7ffdd34a93a5043f826fc18fe0c4d6b1264e97c33280450bdfa76942e4a08a55ed2c568515822688ced2e28943ad2eea5053287a942ff231590fd08796c2ab6095b0ead8589c17761f7b6cd2c76d50b8a25e6f4d2c26cd1d89a9a584858742c18e609730fc5879cc3bd6a3b90f6c87f3d0c0231590fd08556c3ab6a5c4f752f5a94151a084d72e285ad4164ae1c4eb52c572418722fdd2cc38568462b21e610fd087d843cb6155b05ad87d6c12b61d5b0bad8236c2d6a1fdb059d85aec12f6) (ReplayFast.packedGroup 6 0x8bb50ad0a63d43a6e08bd0b7487e2c18960a4b0639825cc2ae6099b0b7585a6d22828f495eba776361002958d0eb285d942aae171f0ad0a13d5176ad700cac6fa6343aae089f0fea87d85331a090f0efcacc33331b1d6919c47a637031a1cf90efc85be42ec2d18cd8c6ce62531e9d18d854ba61143e1ee3f50607706372d1a3b70c0c6f6a342b42c68d0f4ab51150cd2b8490bb088384152e86010f1eaddd32d1b14db5c7a8736dab89c68d8f4ab511471c9fa8dd97a8584b751b0ab56f0676a3611e20c93604685d34299a09d70fb0b8a33651b1d870ea382c9d6481e28dc646a0a343e1dc28d84eca3033051b15a118acac1143cb609d904ad8793c3b0ea340c646c75a45c8a1e5b0aad82d6c29b6095b0ead85d6c39b61d870b1387dec2cf617c751a082064e55efc0d0f2787694c49e9e0d0f67702378e1ae70d0bb082a5c2ce215c919dd9c5cc2feecc0d7906820143c4a429f040779c3611c20a9745da71c363ad2c30d0f1eb6c33761bc00d51fa76c363ec2b10d59868572587ea15a127a692dc3661b15a147a4b03d42b92cdf4d186c235d0c01c30dc300a343581eab5f4de86c27642f1e9d0d8ae49b35bda1b14b50bdabdf543add8d0d855a87a55bc1aa281600665437c3321536f286c52d42f6a95f4e286ce7c41935850d84b18d6047912d784ec86c2765efa269bf342f9f24487222fa15eba6c436156a85f55a7c644363eaaa934f086c30042ada08290614858a42beef5f4ef06fe1251e919e0d8b6c830042ada1fff4d34b183410520c290b148225c16eebc0ce306cce243ffe1761064787a3c3e1e0a970a8782a3c2f6af20ddf00b75d42ce2cc0d722282015ed8a9b7504077f0373052156cde06c53dc15ee15f756067b0362ec21e8ed606c5d85ebe9cc0dab0f8543b181b1d690efca91e5bef2e5c504b9828ac29d616eb0ecdb0dc5f09285f5055ab0033501b1ceb0b75831cc12e609eb04cd82a6de20a310973e2700363ee208930439829cc3ce61d734720831cc2ce6097305b9820ac39d60b1b044d823ac3b3617eb188499b7c2c260a130ff6ad5858ac208633c388748b67eb09657ba08a88327eb1df96a2278fd62b9275d6d1fafe1256089c3f584ec87b643d2e15970f088760c1322580f2599737d7f092705f58227d7d79f0a0b36dafafe12545027d30cafafdf542eade5f58fc78533c3b0642cec2fac21cc3ce61d730639825cc16e61ceb044db47d313eb08c105f07c7d63eaa8e357bea747d63b3617eb1884af5d343ebf7d505ab707d629fa160319d38539b7deb1fff05288315c2dae1dd70feb828dd31e9f6f58449875ac1136bd750b098284c2b361cd30b19859cc179a08eb0be1b1e141159caf5d5409d6fc58c2d2f4d97af9f159481d2f5844982cac3ad61ceb044d825b42c261cd305e685f0c12ea1fed0a8a8215319eb17bb1e54a890369eb1eb53ccf753d610020c817bea82f9b49eb08394c7a713d71ac20892c27ac56845761f8f58e7cbc2d371eb33996c28763d616be98f5e6409cf3cef7da8f58449857b43cfa157d0ebea6e941366fdb54cba8257b81eb08730f39875cc18e6097305b9873ac11361d9b0bf59b6bd7ae9b775df3a89c5505019775eea0b3115b5026daf0e758584c14260c7342ba66dd63d0a588f21579b6bc707209eb0af5877ac18e6167304b9820ac11d61d9b7cba6f5d7820a1612eebac226c19360a9b0639859cc12e6090b0fb58266c16d60a2b0b75a42c5dc0185758be1a0f13f2eb90b105526e5d61426e7850b09665d611261eed0af6879f43afa0b6d0a7685a4d374a09b305c6ad9d4111e0839473a6f9d616561ceb044d8255412da09750b09639d7990233bb3bdf6d9d63ad21df9045e830e42f6aef413cc38bf74b30e16710ae48ceed576afc75040282cbdc4eaf8493e479d59bc4eb087306398552c50decbb4fe3ac9c3548ea6c0f38058253df092087359da831cd68eb154b058d8226c50de3426d23ac7dc43fbed7b5056fb3ed5f0921da105d0821cc14e61e730639859cc12e61ceb044d874ac3a161e6d04b68584c3d9a097505049de844421cfb5be478253ceace15391ee175ed63f1a31590ad08798416b61f5b0bad8236c12761efb3e47aa2d3576b09d965dadf23c129d8bb5f720a25852889b3b58fb8821cc3ce60c7304b9873ac3a16dc40fedac7d55036a1cf90432831942d6a0b8d4cda87c9581f2090b0e858281418e60973044787e2c16561e737d5a666d7536a0a0504476a6d63ad208bd0b3882015916a0b2f04ec8a1bcf2e6e0f90aa5606d7356a0b250f92b03e412161d0b061c831cc12e61f8b0595879cc2d6a0b8d7d5ab4c038d6b0acd04f28f6a3f56b08bd7c248ecbc695d9ab585c6a22d43ad21df9061c85ad4770608bd056f859c42b929e950fef87e342b421e6118ac8bf74b30e1e5b05ad87d6c12b6175b046dbbd042d76093b05d387bec6776c8b5050c82765516b9cc53ab3722d7132a094ec45af39a4111df0b58fffbe4d4151a9f350edb82ddc29ee0af70afb82e3418729f84cf9ac7ffdee6a1def05c6a3cd7c3320a1efb9ac7ffd866a1fbf043f8785c3fae08370e7b857bc133e159f059f85cfc137efe35063fb4cd43d1a9524e99ac7ffc151e8a250b46a5153866b0b8d440aba8d59c6aac854022bc1151acae199049b8217c18be15370b5f87a35144a1d69429afba942c7df9358400b24d42d021e81549a7a4d7c3320936d49ac5ad5efa9c9358fffa04d4102e09770ebb82c7c167e88150efca9e53026b16b57b1a7f8d63ffe1fbf0f0b873dc2bde099f4762738d63ffe9754c71af9c056469f635fa1ab18d43bf2f2350f5b859bdefa9c6358fffba8d5efaa17b704cfa68d7c332085ef51ac7ffc3b921cf770cc877dbe46b15a1491a6c8d610021fff711a648d7a06acc34f11ac7724179217c90f8b826dc176e15770fbb873dc3dee8034e61ac79b5a86a096cfa1ac77b417daf7d4ea1ac7ffd73123b151cfc831cc16568ac97bea877243e2e09b705db855dc3eee1cf70f7ba2c03a06b16eb04b987cad1592)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eab0f4aa18743eaa6ec6c30eeefb43cbdfa1de50e82d9c13ce1de70a8ba85043a2dca1d8fb8823c419260a0910708242c3a160b0b0639825cc2ae60af30fc5826ac18d61ceb0fcd879cc3bd61eab6c0e87c14110a16570ab78287c3c0a1fb31fee760761802156d600e8539439ca1f9f062f87ecc3c0aa01d58bc8ce23403b087d568c700763d2adf7977f6aefb42eae175f49807bfb67312156d0649a9fb4158616c30b3f87a3c3f66d5a8d3f6cceecdd421e3d0ad0a0a0377dbdf79040082b352c4a09e50436824b48ff60b55627a9cf7c29aa89f50e7a70fb63ffe09ed0af6859f4142e15d705eb823dc3dde153f0f5f856fc177ec0f9061c87ecc12161d0b0639825cc3f160b2b04d5879cda3da14b50bdab1ad412bdd1edd0f68223c18faedf8d0f6c75a5045af84976fc878f5bddb23b70f7467bb611261fff0ff1b33b413da15ed0b3e879f42afa1d7d050b8575c17ae08f70f7785a7c2a7e1ebf0adfbf6d581f20c3904af8242c3a1698f50bdaa2ed418e60973044787e2c16561e735d46bead399db1f710fffa13b43c2e1fd70e7b8267c1412bdc57fcc613b63ee288ed0ee487d9c2e2e17b70504af7144b1188ed8400ba6b532da14b505d6b3db416ca08e50af385404ae2e090b063982fcc18d6a940e7b6c200536da0c8105b38279c3bce0c170b0b8545c18720ab5408285ad56f599b6d8fb88282412161d0b0b85831cc12e60b730fc58226c3bd6179b5eb682edd2f89bd6de6b687ddd69a2fa8d0f1e954039adb0801773682f242f921f1704db855dc3dee0c3935cfa18043a6e1e3d0e74665b63faa1f715736a59b413ce09b704b78282412161d0b0b85831cc12e60b73044d877ac2f36ee6db6d7bea335cdb1f71060b855dc2e3e0a095ee28e3932cdb1f714d36ac9b42a2e1ef705cf828257b8aec0ccd36c7dc42c2e1f77054f828257b8a8024d936c20043ee2b46d05e485f242ece1f1705db828241872090b430093efc18e61e3d5922874db68db08016c3682d942eca15e70a8087c04ae2e32110485761b750da1de74be2a51e350db1f710edaa41b416ce0a095ee28e62320db83ad5bd6ae62580db1f7119dd93efd020a150f0504bf714f91e17f77b62b91159819b7ad840087dc43ad2bdc510b08738415c20be7061c8ceedfb8a93ad2c1f825cc169608cb60fa9db94f37193ad841182b9c100a15a1239b60eb6159a09e576d6ae625020a8ec4f6d6c20043ee2ff45045e853842dc214d504d5856ac3b560c730b39825cc13360c9b73e2bc413d35b08010fb88224c2d021e8105288594412a215510ef88315c12ae16d70eeb828dc1872a0ad7d5682b349f7e0c975406be51413ca086d0a96be41465cac32cfd56c2d5c2f6a98f527d28ceed176a0c975406822f5515a15a134dfa32b5d69a16130a7a8226c2d360be50639855cc13d608ab10c7632b610461d9713868224c13861dc305298324c18660b2d0fa9821b418060a4565006a2b6f91e169748568765c100a15a13c9b642b6104609295fc2682b6296a16b505aba2ed531ea0c97055a85684c01daf2d840087ffdca5a16810f40829442e2e0c5704ab85b5c2bae1dd70feb828ddd26a832d0a5abccb5526a0b56f996c7d55265aa4f5064b64cb618728bb5055aa8413865beb4d0a7a60cb743ead52d0eb485ed418728bb5045e85685c68209d94e8685a5baa5b0c97041cafbd3ca5b1f71044987ffdb89abc2d0ef682fb4172609170b1b827dc3fde179f0a5f876fc3f7e8d651afa87f8c11360a9b0639825cc10e6090b0b75a48b412da1e6d056687b3416be0a090b9687ad5b45a17617c2485a3bb45b0c390bb085a3d176a15c919dd9c5cc169e09d932d8648b6296afc2d0b47830e5045b16b577c67f0b610726baede16c20043ffeb02d04c0877242ece1f1704db82edc2aee17770fbb873ddd46a1fe36c16aff53705bbb8d0fdb760b7905af1f50fdbb0d05ca99c82d8a5a85685fb8ad6a8d816c7ffd159a83cd6de6820dc15ee1def04cf8567c2e7e1ebf04df831fd0f9a1fff13869de3d50b20c4d041f856843ffe8058c3e6c999cef1e1e4d542c76f37e79a1db70bdb82ddc11eec3cd40e67cf37374ae1994d1aa3cd5ef8adacd61e6c7ad5fb9983cd8fb3ab213fb9bbecd7ce6a6e95e08aac8570cca68d52a1a0c5f67348263db59ac5cd061ca2ed38b9b0c3958c290ba3f39b0c010ab6820a418521f67044b85edc11ee14f705fba0735fd9a0839063ea33d417d181cdd49a821dbfd9b0c3970866fb3610cad6cd0fb38225c2f6e08f70a7b82fdc2c0ae10ceb66e6e95e08aac8570cca68d52a1a0c5f4d66b6b37526a1f5ecd66e18043c7a278945dab4613159b08930fff87f8d899a09ed0b3e879f42afa1d7d050b82f5c11ee1eef0b4f854fc3d7efdb504afa93d4187215a160c6a0aa551e9c4cd840087dc43ffefd4d054082d9c3ece09e70ef38305c2c2e1e170578827c5369ad4f50faab6d343ad2a80d0f36825b4187215c90bdaa2ed4677608bd657abdbd4e2e60c730a73827ac13b215a1762076d3749ea08e6cda6c52d5a699eb4d8635829ac18e6167304f58326ccfbdd34d8ad087d842d6a0ab53ee7ae6250cd1fd4d840087ffd4a9a17650bdb825bc153e099f427a852d42d6a161f72a6c30e51f19a54de0a6ba6943ffe1d5f7fcca3905501a09b50fb0abe35f09208bd3ee7af9d43cda096d06398a7d3829b0c3974d2bc9342ec2ee4d0f4fb6933dc9bfa4d73268797c16de17570a87876d5fb8af444f326c7ad52b1a160f0fb0a4fd3f49b0c8f0fb0b5113b49b156f45268787bd49b08f10f0485d5d149b1eb547c67c9372b8a0c010ab6820a418521629044b876dc16ee14f77afa771362ada0c930fff87c74113a17430aa982d4c2a2e1e370f7b82e7c2b7e0c1d043fa0115909a1f55626887ad51099c84dd7ea85d7b109b15a10bb087a3d608a09d90ae48c5642e9e1e5b0b0187844c0be095b256a7be363d2aba8cd7c6c2ad52ee9cf8d8efcbb0331f1b08016ec682f242f921f1705db855dd771a1df958c6874db771b) (ReplayFast.packedGroup 6 0xb770a7785c7c113e153f0e9f852fc397e1e530e6fa9df4164a1f2510b08242c3a160c7304b987e2c16561e730ef5b5df58efa8ec50f2f75df7c6fa0b8d68bc8e3934efb0c3975be71df6149a0c1505da8d935c6fa1fe359467adf7c6fa0b8d71be87f8c1366910d0f2f876d52b19e37d8b3887ffd747ad57d05b387d9c13ce0c170b0b8785c2a2e17e70e8b87ecdd4f1d57d8fffae8f50cfa1fbf043f87f5c106e1cf7057b857bc3bde099f0acf82cfc2e7e1ebf04df87b7c18fe164d6b1282c943e4a216104858742c18e6097304c587e2c16561e730ef5b1115ccfb1e9568bc87eb5ac79867ddd1e87a55eb7a0c1f0eef859fc2d7e0abf053f824dc177e17bf042f8287c18be153705fb877dc95a2b99d0eb4830e42b92887d046485324164a1f2510b0a447412161d0b0fd6831cc12e6098b0fc582cac3ce61deb6b1e621f61926bbbd75deadef42e4a0af94c22a5ef414de4fa517ee89c34ef5e1f5304e285594108ab7690fa76def7230ac7bd4bdec7d7ddeaa1e8d429a71ef62f6ab7693e4787d3b777b1cf91824bcef5d77b09d90fa7ad005132a1f5ef9dee4615a48acdbd04b985bac3b36fdbd5ede858fbfb7b15a15bb86f6f76ed21f4f56dead0043ebdadbd8faab50539b7b1e730625bf113eb7b0c010ab6ae8f43f66d53d575e8772410520c290b1485c5c112e15b70edb85edc3aee08f70a7b827dc2bee0a770f0285934187298f97f02831f4166e877967c26baf62ada0c935d1eb86643e9208c90a6482c943e4aeabd7a5e87c74158616c30f1b986e3d57b167d0eeb87ddc2dde0a9f049f876fcdd0e21610a5a8242c3a160c7304b98262c3f160b2b0f39877adac7a8024fa5ec23c41926b409545ea62f5747ab8bd785e85a7df8d1b8bddd1e879bd98d198bd852b82f5de179a8bddd1e8294412aeffa8f85eee8f52e7a1d650eab8547d28f2164d0f02830e412161d0b7f02831cc12e60c7d0fc5879cc3bd6c279048765cf73a7a1e05719eae8f41872fe05337f8571c12b61fdb699ebccf5e752833cf99ec7a351f8ad778e99ec3005a48208f0f19eee8f4151a164d419ec247c18ee14df04efa44733a7b1e055cc4a34f4489275fec69eee8f5fc0a164d5186754f7747a094d0b6b8275c2aee0b770a7785c7c113e153f0e9f852fc397ef7c5451482c943e4a21610f028242c3a160c390639825cc13161f8b0595879cc3bd6d63d0f87831f58cd1d63d8400be12548f22b9751dc87ba5498209e8dd1ec59d42b1a0c010ab687ffd2bba0ab304d9828942a4a1725045283295d46a83cd671aa4f7410520c290b8b8225c3b6e17b70ebb82ddc11ee14f7057b827dc2bee0bf71de4891c413361d9b0bcd831cc12e60b730595873ac3bd6170b061cb8435efba1605063e82fa42f761fbb04ad85d6c2b4e092759bc7df77c21af7850b02831f5fc0a0be90bdd87eec12b6175b0ad38249c189a1e776724ad3d410ee0acd04f2a6c5327bb1fff61eea6e943d7dc3ddf6eeba4d5c332881546b2a68d57b49eddd8fff87efc3fae099f059f87ffd230aff98caeec7dc411261fff6eae83024120a15050b8287b9c10ae0a570f5b856dc2cde1e6f0a7782bbc2dde15ef05f785fbc2de215f104c98764d7aba0c3957ae93efc141e1df9736e85ed54db9e6ddc56ea9b763ade0acd045eb6655efaa09e5043687c95368a95d55e6e62b763eaa8bb5045eaf43579ba0873063982bcc2a960a1b5c6e6f377f09284dd0639827ad050208ab0655855cc16e6169b0b258584c3dd217c32f38613763f160b2b6f766e3763ffe08730eb988f7c18e60b7305d08262c3f16089b0bf585f842c260a130be187fb413fa15dd058c8bacc39d1af5d8fff852d49f7e0a0f0efcbf714117a0ab50b5aa3d25bc1a1d6f05d0821cc2b9233bb06399c5cc15e6154b050d8226c2f1e17e10b0982764163217c304fe6f577c2820c1eeeaec7dc411261fff4d2e825342a9a1d4d040b82b5c12ee1d770e7782c7c3e3e1e3f049f82cfc3e7e15a1772ea205414da1ceb0639821cd42ba17617be468576296a0c396f2e875a411c2be00ef2ec5c3d4cbaef8cf72ec2c943e4a1f610bb085c3d61f214b5055a85ad4c01da65d8b5ab665410d9865d8a5a85ed410dad9950b2f669763ffede9d0e7c82c9590ba1fbf043f8785c3fae08370e7b82bdc3bde099f0acf85cfc3d7e09bf56ce8757dd0ba0c7f0bb082a3c3df20af90f9787ebc2b92e99913868bf74ef1e4c7af42ec7ffd50bb1df97fcc721762adad05d044eb3e350089d05de02e82dddef8a1df91c7270177533a999d4fce82efc3bf2a464cfceeb675b73a17bf050f8317c2a6e1f5f061c85ed531ea8bb54c228263c2a7233bb6c1476e763bf2cb9d04abb54b416adcb9ddcc4a69a5873a0b670ef38585c11ce98f505f370e77004abd9d0b1bba9337b3bed9d0bcfb63d42d1ded9ded26b36735b3b1f557c7a73677ab3a1e0f4c7abc2d42c3dd59dc2ce852d42ec2f1f50bda8543b0b3bd99d785aa4c03733bce6904c7766763eaa8f8ccccec2fdc3bf22588d4cec7f8dd46a83cd70cc85c5c112e1db70bdb823dc29ee09f7061c85d85c219de9d8fb88224c3ffeaf2d0fa48232429921cc90612824943e4a9c9d0ba187d0c29860917061b858dc13ee1fef0bcf852fc3b7e1fbf05048242c18e60c6b044d8d7d414fe1fb31c379474b393b9eed61f6b52743b921f670b8b85edde9f1d49d8fb887ffd413a1e170feb873dc133e0a0904858742c18e609730fc582cac3ce61deb0fff87a55a2f2ff98d04ec20043ee2ab1d5e8e82f242f921767058b87c5c136e0bb70abb87ddc3dee1df70504830e412160c730fc5a18043c7a0c7d0e74874db563b08010eb285d942aae096f0b8f82a7c173e085f061c876d4bd0e84f4de8ec76d4dd0ed51d05288315c12ae16d7051bb8504126dd51dd08ea28a43d2a16b5055a9a71c187286690eb49803c17421da1708ea447416ce1de72f438745b223bbdf90fb8784762a2e3080d08ec30e43ee2fa1d060b8282412160b0b0639855cc15e609ab0635873ac3f36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d22cdd1f8df41366b7fd6241bb4343ade15a118ac8abddcb06e9fcd1d1c283d874708395ffe60e8e3ffee37d64d187efc3c2e1fd7059f87afd50ba1fff51c187c9442c2090b0e85831cc12e61f8b044d877adff32e37d04d9b69839347089371be826cd6ffa9cfd5e5187bb42cfa1e7d0abe875f410a60a170aeb82f5c11ee1eef0adf82db42d26fdb540c18257c187298f50bda85724111e33bb55da877e4117a7c8f04a7b0a8c18e608730485bbe3442c2a8f4e151ee8f5c6fa09b35a3a6f28e1126ab230ba185e4c122e0c370b1b827dc3fde1dbf0bb6873b50306e37d04d9a6c8c6bea36ed044d8326c2d360c730b39855cc10e6090b0495822ac42c2c48305af830e5747ae37d5bfeaec8c3ad208bd7c24857242f6a33bb5d4682554f91e081505a782764765dbb23dbfea63d42d1d9b23f1be877e58f29ab238fb88224dc6fabe230aa687534102e0ad70f6b875dc39de093f045fa060d5a461df949ca6b48e1872e37d04d9adff51e021d697091b120c14da165f0e7585bac2f6a0c7304b9857246776087304f58312c1536f8493e47af3f3c247e37d04d987c9561f2865d43306f88fc6faea2304f38315d1c461df94d346388f47061f2510b08242c3a160c7304b98262c3f160b2b0f39877adccfa9a68f511fc88c2a2e0a374901ae20be447e37d04d9859c5b0460b250efcab6756ffab423561182d9c2c2edb4d05f36b08f6ffab88305288775d5cd1b4238600855b410520c290b1487d9c2e2e08970a7bb420bb047a3830fa48232429920c25049287c95c0461f670b8ba480bc0478023052882d9d24058023dd1ea7f0c2fce1f57490167f0e10021f715bfeb8d0d240614e10e7082b842c2e16010e80830e5268686c36580b8df41366b7fd0eb4a7b0c2b4231590fd0879843cb6155b05ad87d6c12b61d5b0bad8236c13f615070b13852ec17761f7b049d82e9c3df623014300876d59386c9430b73b53150a1a1ce757a0be7139387156d71be826cd6ffa14e72a8ba070c15ce093178216070fc6fa09b35cbab1435c6d19ec3f1be826cc100a17f9057385b9d72ea444f044d831cc13d615a15c6161b0f747ae37d04d987f9c2ec21f8d0473a630c100a17f9057385b9c889e588f044d8326c18e616730ff987b2c13d617f30b6585ac43fa2b8c35261873a42cf2172925736930fc6fa17690634ae5042971b8c3992cb2a643dd198c3dbfe9661c5fba15a118ac87e843cc21e5b0aad82d6c3eb6095b0ead85d6c11b61fdb059d85aec12f608670a5d82eec3ef61ffb049d82e9c3df623015da1a4e0cdfcdbb43f1be826cd6ffa88a50e73b7d042dce087157b0824c42ee19343dbfeb4503c68708010fb8adff43ca209510eeba060c18724fbf71beadff4192e08bd72a185ed46776ef82f2a1edff416aec0434921af90dc086179719dd89c3462b2c94384788324d6ffa0b5b491485d6c2d4a16450f22824ed6e821508df21f8df41366b7fd0a6b87e342b42315917eea67543cb6155b05ad87d6c132e095b0ead85d6c11b6df410fed87fec12760ba70f7d85e5c460295e4c921c55b56ffa33bb13868568462b21e613fb38796c2ab60b5b0fad824c412b61d5b0bad8236c3fb616bb04fd8541c2976093b0f7da4e0c29aee0430bcba1805e087bc450ab2a158412ba8500f021f8df41366e2fce021f8df4136608050bfc8765dac8a1796f7c1edff5de8279872cc38bf74dd427c8f5bfe8568462b21e613fb382d6c3eb608050bad8236c8a02270d049d87bed27069afd0a6b64e0f6ffa1f8d4e6268e0e10021fff64febfa0c16ce1f6704f38305c2c2e1e170a8b858050306c4837cc182f9bcb070b5b0bad82e9c46027c8efcc1edff5b69aba3d71be826cd6ffa1d69045e830e42b9217b50ad08ceedb21a7c8f0a736060f6ffac014ff41c7ffd5d061db705bbae20c15edae838fffae8f5590608370ef785cfc3dbe1fff5bfe87a5589061d5f0bb082a3c2b9209b5414189bf462b21e5b04ada8a0c3a9e1e11762c68a0fc6fa09b3614660a0e3ffee37d04d982b6417b28c0d0ea76b20f39faf8830eb4b120ddc060ad904ec87b65cbea8082e241f8df41366910cfc41e69a571070c010ab6a020c10520c290b148225c29ee15f76841f8df4171aac0d041cb8114166d80838ab68324dcc06c7030aa983075b0061f556268b8df41366b7fd05c685ed59f1a884ce381c55b41926e37d04d9b540c16fa177d047ead34566068ec50aaf6cc0e3eaa802571beadff43ad21df9770185ed43db209d959fa909242b9e154f04c88d8343f4a4b32ea81ef80d7206e37d04d982e35526a17610a876e40fc6fa09b30eb4877e542061e9505c6aa4d43b6aee030f6c82764e49da103f1be826cc15b28ec56f016f80e1872f602ef01f8df43bf2ee03f1be826cc171ab10d5d867d80fc6fa1fe304d982e350c05e6038beb878ddf4063988c301c7ad5b339fa03f1be877e5747ae37d04d9adff418720b8d4886b94358e1a1756c901c7d24119214c90e6482c943e4a216104858742c18e6097304c587e2c1656089b0f39877ad8806e67d1cc47100ff006e67d40127e00f5006e67d76067600fc6fa09b3476285d7b5007900371be82e35c6fa09b30ad0be8032007b98912c4b7ff5c6fa09b354feafff76ffa4fbeeffef8df43eaa0b8d71be826cd6ffa17b560366dff61802156d0fffae8f5c6fa09b30eb28539439ca16e5064e8779c12ae0bb70f3787c7c2d3e1e9f0acf85e7c3f3e151f62fe82c9528f2090b0e8585c2c18e6097305b98226c3bd6179b05c6a67154f8a1d1ee2fec30e5c6fa1fe304d982e35221ada4cf4fec27642f1da9fdc7628543b93fb08010fff829442e2e0c5704ab85b5c3bae1fd7051b878059cd20c97061cb8df5f9fa8fd572e282d5c117a1db50ae48ceed747ae37d04d99c5cc2d2e15a16c8666bf7c6fa1fe304d989bf4ccde4c7b1fee85e5c3a8ae2fd84b18284c14f22617044d7f3f6171ae37cde7ec593c13b2fa00ce7ec23c41926ba3d71be826cc129a174d0466853342ea60c170b6b8275c2aee) (ReplayFast.packedGroup 3 0x9d630a5aa44133ac7e37d04d98215416561f2b0455831cc12e6157304858266c2dd6169b10b0af5d372c71f71044987ffdc6fa83a30482854143a0a17050f738215c14ae15b70a7782bbc2dde15ef05f785fbc2de209930f4aa8e8c3ad21df9045e8572418729ba30f92b418d28c615a10400b8df4136623df5e31a498c3dd25e711d9789cbb24c7e37d04d98592c6dda0b73065589b5378c7e37d04d9896e411560cab0ab982dcc2d36164b15ab8584b28c7b7fd0eb785ed467767c8f0bc7a91e412e61ef305a58786d60c617e105d08b83b60c71fff59e47418f747ae37d04d9adff4296a0ab50b5aaea3467768f490eb7821cce2e60ba1063985e3c15e6154b058d8226c2fc2e3690b0982c642b3a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f170f5b826dc12ee15770bbb87ddc39ee16f70f7bbff55c6fac3a30e9b822f51ec6ef63061cb8df5fec6e70177ea7fd8fc6fa09b35bfe876d57059ef638f92885845a321ce8c7b1edff59059f763840087ffd6ffab96305b285d942bce1e570aab85edc2cde096f058f85c7c193e0a9f04cf8767c173e818361b1b39a43c1dc363f1be877e4117a) (ReplayFast.packedGroup 0 0x71be82e3410021fff71bebdd8c3b920bc90be485d9c162e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b68 : f 68 = true) (b69 : f 69 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 97, 99, 137, 138, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 49 ||| neg 68 ||| pos 69 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 137 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h138 : (2 ^ 138 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h73, h97, h99, h137, h138, h145, h153, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R5.H2 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b48 b49 b68 b69 b72 b76 b96 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd9e).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R4.H2 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x39e).1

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
theorem Packed32Bank.L3Proof : Packed32Bank.R3.H2 := by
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
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x79e).1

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
theorem Packed32Bank.L4Proof : Packed32Bank.R2.H2 := by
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


namespace Packed32Bank.L5Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x79e0d6c820f03f7617dc07dd0deec09b007ba19dc0ffd86b706d642ffb81ff06ff417f807fb0efe06fe817f619fc09fd00fe80d7075741abbc12b00aba195c095d8716031643dfb077e0c2c8197434b800b20c5dc08b80dfa1afc1b9d82e70767415fb04ce017e81e6439f8353a0a9df064e0dcc833f013f60b980f1d01ccc31f811fa0d980599826603a641533803f00a641bd80bdb004c00f687c6607180b190f768346014643efbc1ef80c321a18021986bb02bb439db0c0c040c863b411d801da0fe9c1ed80eda07e81be9875b025b40efb0dbe0f36877a434d814da1c6df831b011b430d800db0bd60dd6817a609e80ee905d60374c35d005d21ce9c075831d200e819ad82df00df436d305b406b4826b40ad03d5a1969e0eac06ad0f340334c34d014d2026980ab072b43afa0cac04ad0f96e0f2c072d0d960e34c165818d2032d864b07ea4125a0fa817a903d4f838b018b43458375305d401d4876a60c2c0da90cd485f306f34135382f30773403501b9b0ce606be8273601cc1ecd036687aa02b340d53c3550155202a81ca9832a03d3409530da60c54822a4069801521f29c1a980a9a194c094d86ca02ca41c9b0e940326829340498189a044dfc3098109a004c1f8d83e301e34371b02940c94824a004a61e280e2902c6e0628198d0d1404c6c1450031a022987a303a343852068c1a8d0614f02140414800a07f260fc817c903e4c37900afa0bc901e40e468323702460ee4837207c3605c80f0d0ce4c139003921ec90764036482b27c0590399204c818c982320343401930cbe0c86824343e901e92010dc369002920e48064986920292404930e2406248112412f80c1a017de1848084900240fc4c38181f120c0d86e200e243b120d8805890cc4e098801890f440744c08180d121a8982a200a241912000c04890c44fc3fe82fea1bf4088987c2007d40e130d84058480c2074260d0819090484e01081e0907040304c341014121af58702030240812180808090004f0c7a047a87fc03fc61bf00bf101f8c36e83be20df10d3a04f8807c70f78077881bc02bc602f01cf10f3ec09e01f6a07b501da073e83dc7c0ee036e20b700371875c07ad4356b055a015a839c43168116a0671c34e014e202701c71831c011c43e6b0438003887ec436681f6217b1e07b01bb105d8059ac3a680a6a193580ec076c41b6219b009b1033ee1e340e350d1a051ac03603d620eb181ac06ac4306a00340ab10158ff03ea0dea872c032c604b019d504eac03a8116206d400b187cc00b541e6382cc034c419a809ab0d3e0c6a803561f5409310098838c068c414fbc06a81aaa055419558055079543863061802188395434a814aa1c55c306010aa0b94003187f403f440fa30de801e8837440ba0367a19d1f04e8074a8074009f61ad01c7d0e4ac1928092a1895056801688734706680c68823407c560f1407150d8ac3ea01ea207510da805a880d478754035440aa032a304a80e8a814560a500c7d0c8a8245061443c2b8214011f40428382b07c80c3e80056087c1b9101c88764036440b23f0cc80df287a4017960e90069104f2c152000fa01e40c9187b901b94092380b907ef4312001cb04480fb286d960fbc17bd03de86ef02ef4077bc3ac81aca0710056586590099438cb0ede06de816f43378137a0811c2f4800221fe00fe181f802f843bc30ed206f08369403780bc219e1f0cd204d282780078606e00ae10670c3d4801c2073d03520fb086a9707b0055280a901d861b600b6101b0c3ac0394a0d6102b00cb08629782290029412c002c30f300730819860f241a61053082490098418c3878901894344808c30c300430808961fa00c25021283e8020943f8bf87af05f141d7837430de205d08771609c401c506d0035ec0d880b4219a1c1340358a01a01ea183a8073140d430d500c6280a843940118a0ca1e0f44074502500c50c1688068a1abd815106514114200a009450f90e01440abd0f220790c34880e421b21829103114088a18440b210422f8748034840a401f0b04900f108388602bc06210d1082880088438438308010841b08304302c2041087f060fc017c103e086f002f040783c3d080b8219c009c1807007b041d830742034286a1415080d821ac1c1580390a02c01cc183c101c14360b0582018281304318001820905f878102d04180806830ea006a0815061940094100a00f20c3ff01c820641c0ff0348203f81df9837e00be439f3067c0520813e431f011f200f9e1cbc1c41062005bcc3af032f20179821003e043cf207801a790e3ce0cbc1b81063c023cc30f01f721bb9812f00e04177203b81d810cdcf87ae062f433001d7300c00f4081ae60e8008bd0d5c82ae01a040573832e012e4317011730f9c079c81ce6028000bd0f9e82ce074e41a73c0a70390204801881828e010e43073041c0440802043e000e0217d9c0fb03a0205d81901804003804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161584d682c22342b04bb079d86442382b0e1d02298150c1c8610888ff2c3e1413dd17e585b88114c16220ef505118105c142e04bb075d83bec1b4e19c50766837341d6910e5881082d2a3ecb0e51058b829ec16f5136585c8814623acb09970ab2c6b042d511965859882be222cb0a5907ec82a522ccb04ad08c8469961bce0a7b023d848e228cb04bb079d848e220cb0a1d07c983c8c1be91ba5824482fc2274b041d0b5283fb22b4b0a1d07c98148c16460a928b52c3ffc145a042d0c6c472961f3a04e70773812ec1b76041704cb85c041f851d25824a85c04160a10f1074b4789614020f3b04c38151c1f020e190e98460961e860b910728839ec0976098702a3838640a7119c585b8815241e920ff08b62c3bec17f604bb07dd8111c1f0e051902ac47d161cf60d7b025d83eec152e0e270d42465161c3a04fd07ce869c41fcd1a45857a82e441e860fc30a9482ce2208b0565025c828a426e11b85828c83962270b0b710728826441fe20425054a82f6408b11a858b8082a52250b0a73058d472161b4605528a42c29cc14951885822982a5c14ae170105a98150c0ada0fa502594641608a617010f58478160802056505f98262c14960a7105f4837a41c8204b9055446fe609920e61075b8123c1f7e0b9f055f82cfc2d520f3b055d826ec177604bb075d836ec1f760f7b07e3837ec1d8e1a7888bcc3ffc1eb619d9056d469e616e20ee307f18104c1e7e0b1f05d883d3412e20b310518811e41fe20ba5070247ae61f260fff07e6810741436051b0539835cc1bb60adb07498264c3a7309e30a9cc268c0aa519398b808790222730e1d022983bf413fa0bc2891cc2804174210d08a1cc3cec1376047b025d836ec14f6041704cb8379c2b0119d98539835cc0a36041d07f6814b41c5a18d88a6cc10cc1f0518d986b883e4c1ffe0a0b06ed8648226b30ebb055d475661f260fff058d8126c14e60d73050d82f6c083a0fed071686d0220b30e930fccc11cc14e60f5a8dccc139c1dce04bb06dd8109c1bf61e99896082a522d330d7107c983ffc1636049b0539835cc1436050b05ed810741fda052d07168648222330565050e83e4c08a60f4b05e58376c143213e10b34839cc1c9609ab07f4829743ed2055307e982d4c15060b6f05a2846a413ca1169076547da60aca0fff07168131413a609e5071d845a63b920d730215459a60aca0f93022983ffc15960a3b08d482dbc15060b5307e98154c1c5a04c50c14446a6205205648f54c15b4096516a98500812843b8112a985b88114c15060b53053282a54084a0d9907f8811440a7115298c788105a32531cb10b80444a608020d710538811c41da209d10e64450a608c60aa88c14c298c13a5102985a2812623f930bf102a98271427930ea504f2477261e521ec90774837e41f711ec9850e83ca416f20a5d07f44732613020ab105f846326143a177107f447d260ace0f17057181232269309fb05fd83aec1f760b4707c3843022c930da5023283fc414f20f31057c4612608020a1d04e4856222f130d73056d46e260aca0da302628274a2b130401050e83b241dd20b4e8b44c2dc41f0a0b31054a825c4178a18208844c2d4c1f3a18d104cb46c2609760f3a8984c534412e11d098260825c408420f808884c3dd413691e0985008114c14420fc10cb8810e416860e19051282d4a2fe30e19051c46fc61d4a18c089f8c370c3be30a8305a9457c6098e0bc7023c828123de3056507c982d94098a040505f18154a31e304bb02a3443c61d760fc68fb8c12ec178d177189b883ef413391371850e83fa4147a0ee88cb8c28041f820a21059c459c60ada04748d38c12ec09cd1271857383b9c1d760dbb053383a9c17aa0a748dd8c28741cd2043d07fc8124c12f209e88f58c2d4c0a860fc28d58c36241d4a05528e58c36ec132d14b182b2811cc12e60a7306b983aac17b61cd08e98c28040a720e21051c444c614960e4b0539839cc17960fcb07dc82de2306304c504f2440c60aca0ba9029281594168a0a290774867461496054b0539835cc1bb60dab0e68c4f8413c914d186dd82bea31a30dbb07734434615420f808fa8c2984175d1751853083d3a36a304bb05b344d46176216508ea8c15941752052505fc4454615060a2502ac4594616260fa5070282a541b8a04788c28c3ffc1fda046d09c845e461f7a19908dc8c3aec09f5139187ff8107423420fec8cc8c2ef413391191827182f4a3d230565025282a94354112918562827923923052904ce452461c5205548c48c387408a60b03024183e7416a6056d0e08454461d5a0bd28c88c28041f420ea107c0458462b820a008d08c3ff41d4609d28e08c144c148604b28c08c1004143a099506fa45f8614461d41021144f860aca0f9307ff82acc1d6605528f70c28741f260f1d024e8154a39c30a010dc083e841d4214008fb0c11ec1f011761825d836ec14f6041704cb8379c2e021ea08f30c3cec1376047b025d836ec14f6041704cb8379c3c8117a184be811f41f3913a1850086e0408c214008cd0c39841ebd11a187d686a823d4304f50f2045a860a620f808d50c35c41f260fff0296838b417e205530585813cc1fb5132187168154a3a430a3302a945486097604168c90c2fc414da05528f10c35c40aca0fff02248292417e1142187d68154a30430db107f84408616e60eda8fe0c5b041fe117c1873283db4171113c185b682e223b830da107c0457061342046107c04470613ca1ec1825282fc22d830dfb0d60c36ec137512c185b88392416920ff08c60c5d0417d910c1870c838e23e830f3305a945d060a5a0bf08da0c2eb40aa51341872183e723a830e1d022982c0c090612808f20c288c08460e43070e8114c1f3a050302a182d4a3f030565079c8520237030e1d06be829f41f391581870e8114c14460423078182a0c25030f9d052182d4a29030565029282ea415b11f01853d8379a2e03045306d982ecc16a51d0185b88114c084a0a2506f283fc416a6099105a182ce228030f8106f3829ec08f5) (ReplayFast.packedGroup 6 0xe9305eb836141eb604db056d8276c15720da50539839cc1ae604f306f9812ac09d60ddb029d827cc15960bab04f582e6c1b56051b02058436c3db60a530aed83f3414060e9905b282ccc175a18110758811c41caa1d748aedc3ffc1bda0bad0a6d47b6e0aca0f9302a9826941d8a09e48a6dc3ac408e21a94886dc15941f260fff05518268c0aa61b9b06f6814cc13ca054507a182e4426921c2d0960812ec3e5a0427054a46e6e17fe0fff07e68280c136e0e99077a82adc0a8a04c90f96866b22937040106b8828741f261e7504ce83fa417d20b1b078d8126c14520a730739835cc17e60f5b02258372c17b60e9304c98647413460bf502a9829c41c66043305f185b3415c20ee102408276416d11f6b850e82a741d3a09770227812743cea19d507f4828a42d991a6b8d49861ac12ee044f0ff1461ae08020d71050e83ffc32560e8105a883d440a021473026d83b6c1ce60b7306c582eac13d60b4b07f4871cc1c1a0a0d026e83f341ca9192b8200835c40aca0a1d07c983ffc20e60a810570827841c0204810578827c428e60f5b026d82b6c1db609db0539839cc1ae60b73027983e2c09560b6b027582c6c1bb609f306c582cac175609eb06d583dac0a360b4b020583fa417d21c730c05810b41f9a05530c8581474167a0e3d055486c2c0a660bad04f2860441caa0d79070646c2e17fe0fff07f682ed416e9190b82b282874133a0f2904e282794154a0f2505b44602e143a0fff06f686bcc133a0f29026e814341fea0bd106fa83a3408e11af382b2828741f260fff028e839a408d20aa90f39814cc175a09e50c08835e414191e7382b283e4c0aa609a50c18471ce174614288a39c264c174614c28839c287425461eb305398292c1eb60be90749814f42ef91eb387c9811cc141604eb058d8376c39a61b3304c987a4c2a711b33820083ffc09b60adb076d839cc1ae60b7304f58146c16960ded07f482fa427a6098102b484ff227a7040107c983ffc1c820b410206814341bea09a30da04734e08020d7102b2828741f260fff0516810b417e20553075287a4c09b60adb076d839cc1ae60b730595836ac169609e507f482fa4138a0f290594844d413391e9387498278c2ef91a9382b283e4c1ffe04af0c248292c1c96054b05a5829cc1ce60d7305b98376c16560dab028d83b6c1d26099304d18118c31051fe38200828741ffe12a30f018127435da0fe905f4814f40ad20e3d074983d6c09b60adb0539839cc1ae604730505813ac1bb609eb028d826041c820b410dd1837b4081a050d06fa8268c3d291ba386b8815941ffe0a2d021685a9417e21ee1075284e522547040106b881594143a0f9307ff83a54132a0fdf078082c7429860f5b026d82b6c1db60a730739835cc16e60a0b06ed8362c13d60dab05a583fa415520463070683fd414120d790216856f22987056507c983ffc1d26099304d18118c2f060aa907f48292c1c96054b0539839cc1ae60ddb0595836ac0a3618828bc1c15941f260fff04c58362c17160a730739835cc1bb609ab070d83cac310705530719828cc13ca0ded0516827123a07040106b88159434060ffe8f01c4ff41cc20bbe8d01c37b4141a0ff502a082aa41ba20d7905f88262413c913fd87ff86d742efa0f5b056d83b6c14e60d7305b98146c16960fe905f4846f42749177d86b881594143a0f9307ff8264c323a0ba304d18118c145a099d058d8126c14e60d73029583aac0a160bdb0fe4456f617e213c902a9446f608020a1d07c982ffc1ffe0f5b026d82b6c13b60a730739835cc09e60473050583eac16d604eb06f582c6c1f3609f304f583dac0816112904ea8267416ea0f2905d18137409521d7504c0837d413820fa905e0837041b5a0bb50a6c8363236bb0d71050e83ffc1f9a191d07ad8136c1db609db08bc829cc1ce60b730279835d408e60a0b07d582c6c13e60e6b04f582d2c0816112906ea826741fd20f2905d1813740aba04a90286814d408120bd08c8ec28741f260fff07498264c174609a304ce82c6c09360a7306b98286c17b61d2106f6457b6143a1c6d078e8127421da1aed85a584db416e609a3076d8264a21db0a1d05f4876d40a7a105889b6c3e4c14960b4b053982dcc1bb60edb02a98278c1d251c6d8a9685b3228db156506fd461b61df6152106fd83fec1b760a7b077382e5c245919ad8dcc82a54370204270713812ec1f760a97028b85f82215b0f3b0b5447cb60942182c8b96c7f042d511b2d854a84cb6084e1d2d8d8485aa22a5b0e61075f464b617620b0507e383aec157616108916c6e042fc11c2d84c38151c2fe1182d850082c542e020a9704cb812ec1b7609c704dd827e41c620f808b66c10041ae20565050e83e4c1ffe1e7507f482fa41c52170d053983aac14360f5b0ad283a4c1326099d04d183c6c09360e9b0739835cc09e60a8b028582f6c1ee6055304c0838cc14660dc104e0827941bda0d89070482fc22e1b0401050e83e4c08e60deb020d82c6c1302099d05e0837040a460b2307918394c2b4a098d026d82b6c1ce60d7304f982eac13d6051b0eba839541ae20fff07e6810741bda1a9506ba83dc41cd91d7587ff83fd41c1a0a2d05e8479d6143a0a4b05a5829cc16e60b1b076d8569413391fb585d1814a4132610e507f4476d63a6a04008adac3a6c130204f307b947ad6143a10350539811cc1416112907f98102c16e604f305a58276c30691d3587f482fa41c52113582b4826023c6b0a7306b982c6c0a960adb04ce860d637aa0be8881ac28741eb61e050deac14f41d2513d586f682674250a0a1a8ceac287426aa0a7305f983d6c2b4a099d024d83a6c1ae604f3028583dcc22511355850e811cc14160b1b089482674081615a502798276a38ab1ca5070e4515613021f9904c9441561ae20565050587b04272b0f9306ed814ec1666055288cac2a940aa51e9585d687b822d2b0fa505a946a561eb604db0539839cc09d609f304f58419417a20a0c898ac29cc17960a2b05dc87542222b09c70f0ac7dc40a09)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb51830827741bba0ab504d383e9c09760a7b04c38391c3709271185b88105c142e04bb075d83bec130e0a4707f881464084a05589888c5e1c52812111874182c443eca0fc29b08c3f142cc92611874182c44156a09a706d382e9c1f4e04bb075d836ec14f60a97050b8121c1c8e190504d48289416b12be1874182c44156a09a706d383e9c09760ebb053d83bec130e097b0723867144cc126e185c882ce275c3186b0fda8b38429361eb50af64b3861ae20565050e83ffc168a11bf0514835cc1fd2050b0745836ac0a360bdb05258392c2a7e22610539839cc17e20b1b07e5828b4133a27c106f64998616220dc502ac84d941ca1226186b883ffc15120e8904c4897041bd92861936086bfa60c30e1d07ce8651471012fa182298120c16a60a97074b8265c09760ebb06dd8101c14ce09bb02188f284161121a186b883ffc1636049b0539835cc1436050b1f40837b279430a010788812d41f0204d507e0829d261430d7102b282c6c09360a7306b983aac0a1611c09990c2e3415a9232182298381c152e0b89027682d4a72430d7102b283e4c237e300106b98154c0a160dab05528521a64430e1d022983bf413fa342191c083f0a48430e1d1dc0811f412fa0f9d1fe0c379c14f6047b0b5449f060aca0f9307a28374413ca0f7902998398c3dc125c186b8815941f260fff0776828b4085a1ab105f849b061ae2056507c983ffc14960e4b02a582d2c14e60e7306b982dcc1bb60beb06d58146c1db60993074983a8c0aa60a330719837b413ca0e0907964a5061ae2056507c983ffc1496054b05a5879d414e60d7305b984db408360dab076d8294c13261f7f076982b4c13ca0ded04c4839b277030db9077a8ba0267031485058d48e063a5a04169ec0c3a0c162217e50fb28288a73030987052386e126303056502928f0027d030a6d05f84ba062d523681823d87c0465013a818bc88287255030fa904c04ca061e7609bb025d836ec082e09970bf04e20609ce04bb020b8820608462a0105114bc0617ba09a89b80c108c14460b9306c98374c3e812301820082fa41fd20a690594826027203042313008288a62031a15020b4840609920a949f00c265c1b7609bb0c884980615060f030e0a4a80609060b030e0a48806090616649e00c2ea41db12c0182b283e4c135604db0ac38279260030a1d06ed82f6c14e60d7305258126c237e0be907f482f5c08d21c908d7fc14a41fd112ff850e83e4c1ffe0ad3075184f523eff0a1d07c98292c16960a7305b982c6c1bb60edb02a98264c1d260ea307f18267230ff0fe9029481004143a0fe905f4838a408d20fa90e9f446fe12e6054b024d83fa40a52195e8e5fc1004143a0fe905f4838a40a520e690534874fe2b6a099c8a9fc67440ac9193f82b281514168a17df05398292c1cb60f5b07f48264c0a5205628befc3e4c1ffe0473024583d2c13960b1b06ed863640aa60ded07f682f3412ea1e5f076d82dcc16960fe902948668432bf0a1d0eda826723cbf0f9307498264c1dc60de3021982f8c13c60aa30dbb836a4334204010500828741c3a099d022e814a416ba0e5d07f48392c1ce60af3056582fac1e5a0fd5071a82a64143204d907d483624130204b1022083d0415a212ef0f7782f241f9204cf056783be41b0a11148f77c733c315e196f093744bbe14020e1d06ca82e5408aa04df056f83b7c1e1a0b4d0f278159a32df0a0105b88134417ee132f0207449be14020e1d0229854bc13fa0dfd053b826fc1fde049f04bf8361416aa13f7025d83cec08ce0f810748829d2315f0e1d02298128c083e0a9f0997c36143c2a13f68a97c280416e20e1d0ce78378417c20eb7021b838dc1b6e0d8505aa84fdc09760467027384d0414e919cf8cfb8593c09760aef070f8361427ed1ccf85b88114c139a0abf053f82fbc1e3e0e7f06c282d3416aa13f70f27c6d441f19164f8cfb812ec1e0e09c7020b83aa42a1e04ef06f7827bc16aa0db908c7828543a49118f85008423c08461b8106f3849c414f60e910fb04423e1c3a0e4307ce86c3e1bce0a7b023d864422a1f13f7077c83c54092a0d85058f829e4158e0ec706dd83eec132e09e70dc087a8227ef0f0704e383aa413f119f78500838741e760aa702338139c1f020bd507ce83a4409aa0e43053a46dde08020d71050e82fa41c960b4b073982dcc15e609f3056582fac0ab60ff307968158c086a0e35051a82c740a520a99050c8376409120a910238826041fa20f40885bc10040aca0a1d07c982ffc1ffe1a6b058c87ed43ed61a5707648372415ae0b010c248292c1c96054b05a5829cc1ce60d7305b98376c1de60acb05cd836ac0a360edb07498264c134605530719828cc13ca0ded056283f3414060a11054c4695e08020d7102b2828743b0e0e8102a8837c409ae04f705078143c131e0d8f05278140409e20ef10bc38749c39ce0a73058d8267435da104505f4837dc1b52053d0734811a41d260ff704fb82b6c1b0a0ab906d2835cc1b5609e502a283d0c385a04bb02648109c152a12e78eb285c0239cf0565050e83e4c1ffe0a4b075583d6c1fd20be904f283a4c132604290514836a40a8a0ec50771814f415460df704ce864741f0a049b07e6835cc151e0bdb02a98378c17c60a33074783fdc1fda0bb104ba83c3c310e0b708e93c1594143a0f9305b28671c14e60a4b07ad82fa41d260993029e838cc13461bc784ce8154c09360d7305ed4671e143a0f9305ff83ffc1e9604ab058d8267435da0be9029e839a408d20e93050c8269409b60a530299839cc1bda0ef3056582e6c1f9a0a03050883a622f0f0a1d050d878d40a351d878cd08681a2b0f0e3307494661e0aca0f5b056d829cc1ae618d906d584a42290f129105f84621e325a04cd07f281054142a0ba50c3683fc4086209f904b886e441b8d1a078200835c40aca0a1d07c982ffc1ffe149b0d76841141fd20be90876810a41c520da9029e839a41c7a046902b483d8409c20ee107ab83b5c0a6e0f3705db83edc1aee0af104f8828dc1fae) (ReplayFast.packedGroup 6 0xe1d05438261c0a8e0e19148283dbc1e860a390e98878941f860abd027482b041c2e0bb109844a4160aca0f93022981494154a0b1f02a983d4c16a60b130c42488164de22cf111044b01656d20b6f1504835cc0a1604cb076582f6c75f22229104084b04082e0517025d83eec130e0547071382a541f0a0b8518bc827bc163e3a8119c089e6275f30e1d06de88b64167e317914bc8130c16063061055e8b7a45ef212c10d964bde61ffe09fb05fd8ddc41d760fbb079f82d1c1f0e0e4d070c89bc46b31297999dc8840262f30d7102b283e4c1f0a0b8504f782c7c168a0a290818883a4397e0a19059283c941c9611a9078c82fc40aa60e730269810241f960f7899dcc3874144e0e271b2883aec1f7604ad022b8145c17a60fc305b183cf460c126b987128379417ca041517c8835c40aca0f93022982dbc54120d730285836ac0a360bdb04f282d14158a0ec504f782fc40aa60f0907e98f0e41df60ffb1114812ec14f60dbd07cb82e5c45b20b53110082cfa78730b7107f88b36477d20a4b072582d2c14e60e7305b98156c1db622d9059f864fc54320f3105568293408ba306107218be844a320fc3050b8385c1d760dbb050382bec51d122d987ff81534216d2cd985008114c1ffe0dbd1d408ff2441020b1b020b8285c14e604bb075d83d6c17ce0a9705038369c08ae0b5310b88120c135a0b3f183882f4c0a9a0f81055183d8c15263061077182f8c1c8604d51d4c82c7a60b32421023f48166143a0fe905f483ca473a1279985b78386414521031118c83dbc1b523de89acccf7a41edd25998f5c8647273330b3f07a683cfa63330db910ccc88647f821b80974cc36f4443136999774888624d330db9114c4ea661ed209bc954ccb2647c021700914ccff2432213c9985d18267259330db91b40864424933056504c28f06251332ab1100c4c2661636049b0539835cc14360bdb19b44ec6634ca27b0958cc384422a133199db483eba46330565025c83ba25a330fa306d18e6224a330453079d826ec09760dbb07cb8265c16a60fc508c84e8661b722218950cce6240ac60492910cc2bd47b513c19850e8ea0431923ea9074982fa41eba29d0900cc28741fd20be9118083ca44dd13be98e5f861fc67d30b1f06d283dba7bd30f43051c4b7a6152e0b97025d829ec084e0ffb0f4c487a62a7e14b111804bba67f8236e98bd0838724dd30f730734813cc1d36099c9174c10042962153f07f482fa416522a809474c28043a120b089074c1594168a153f0e5f4dda616e20de50b244eda615ea327095b4c3a0c78a1336987c983ffc083a0fed0216850824ad30fff1be4825d41aea0f211b548faa41ae6051b12d4836f478d2226987308137a78d325891c348a1a448d30e6105cf4e1a61cc20abe9434c81a460d30e61075b481a65f523fa987308123a5f532da906dc88ea47b5211391880826fa47530e6107df4f6a67f9216a896d4c2ffc6b530e6106df496a61326334914a083fa47c920be89f54c126c15b63bc89b54c10041f260bff07ff83f3475c23a8105de83ef416360f1b024d82a6c1d361e750539839cc1ae60b7302798262c1d560eeb050d83d6c08760dcb022d82d6c0a1604cb05ed82bac1ee60ded054988f2463912229877d837ec1ff604bb06dd829ec082e0ee705cb864e27f9309bb0c94879826f9311790b4c8ef267502099295e4c26ec3252143891e4c15941f260fff16648a3241bda3cc905494c72608320a331fa482e0c1302318107d48384c1dd20a8d0e814f326232a19869664c3e4c1ffe0ded0e908a3260aca0ec502018274a7e930fff07e6829541fea0ded0546837d26693040107ad83b6c14e60b73023982d2c1fd20be902548aa027c930401050e83e4c1ffe046907d4826741636049b074d829cc1ae604f305358396c1eb6046b07b98264c1baa0981059482d041482056307168134c0a6925898730810ba73130a1d07c982c6c1bb624709f44c1004143a0f930c358a4242f0e294107f482fa408d20fa904ce82c6c1d360a73027983c2c1cb60f5b07b98264c13020b290720829040ac60ed3056981424614129098200828744d820fe905f483d7409520fa90a2a4a82609363a8108df488261ae20565050e83e4c237e178714a0872fc340e0d73087682aac1b560feb05ed826747ce20b1b078d8279414e60e7307ad8b004132605530f6d8262425fd26f188df835cc0a161e2116788c44430fd2cf187de87ed450c124f1850083a44566128f1851882c2261e3054317b88a5c42ce12f7182a187aa26ee30efb04fd837ec09760ebb06dd8105c1cae0ee70c4883f0a72e30da31a384a5c616ae0fbb0733485c6090636109f38c15941f260ec505628154c1e5a21a09938c6994436227b11758864e268e30fa31238c154c13c6099c9438c3ec427813071850083c44135a0b090760844224f630e1d073e8fac257630a0105b88265c172e0dbb053d826ec1ff60f8107c883fc243631465020b4fac616fa0f9c9758c265c1b7609bb091c4eac61d7a0e749558c3e4c14960b4b053982dcc1bb60edb04c983a4c17c6041302a983a8c3ce937318ef883f0a4e630a011d188387256630b21053a4ccc61cf60d7b05bd87d1409760fbb053d828941df60547054b8389c162e12a90c824e8c67fa22f9106ca83e5457c13c31850e83e4c13260e9307d18368c17c604130de34ff4614020e1d17c8836541f2a0d8106ce8984247a31d65099685c0479a135d18eb285c045f2139d182348267253a3053d04ce4c7463a5a09c690e8c387417fe0b9d053b83e3c09fe09ff07d9836e464413cd185b889d441f8a0a9505d2842b4097604070b96814440862161493a8c114c16a60fa50e9682dc4084e0a9505e285cb472a30d9104d8813b4171216a909ac8141a6ca304270713812ec1f760a97028b8641278a30b1117c881454338a0efb0b62812ec1e86041707e14be461c3a0e830588890845d22211107288f6041c860f43073d825ec60c204bb075d8377473012e91870e82e441b222711104083f0c1c86))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ab10539839cc08e60a2b058d8376c1f96099b051d8c17475ba0fa306d1826740aa60e69079283fe412f20f2106f44eb760aca0a1d070e8c57417220f4315ae812ec082e0fc3079083b7457ea1945027283f745cba099c95aec3874150e054705538119c16720bd512788a576157a04e898aec15941ede0f3912b44b97608020e1d022e83ca4328a0de907bc82af414d21a4504c082ff40a820adc982ec1594143a0f9307ff8a23408260be304ce8154c1c5a04c519464b676143a34ed07c949676173e0bff06df83efc157e09bf075b8123c0aca0fff021782adc1e1e04df0b4c845e46bda09851be48ea041d260aa3168e836e457da331d07e68adb2663b0b3f026484b9c52392d1d87c282e1413de3c31058f4a4760aca0a1d18e884cb43aca16a9079d826ec177604bb06dd83eec1e421bf90223837ec170e0ec715fa8267409720fa305b78e3b413dd2bed8c288286c14e60ddb0264897b26bdb31ad023f497b6143a0f931a368df2475020e9313368b4641e7e0b3f1ccc827bc1f0a2fcd058f8d3b608260be312464e3b616e2045306e28dcb4152a0a7907d28dda4174a392c95b6c3ffc083a0a1b028d829cc1ae60b1b056d8ea044b31316d856d8ea041d253e6d850e8126c79323ea89336c3ffc1f9a3099020e8ea040a36178912cc4d1b61ffe0dad0eac83fb475020a1b028d829cc1ae60ddb056d8faa4451a0e9291d6c299408ca0ff105a9838441d5a28f094d6cbc041c3931ad8500838741f663f2d06ca82e54133e09df05ef828fc1b720af518568291409be0acd19164c2b61efa04de9056c4aa41f853f2d9de6839844e59372d86e2865924e5b0fbf12968dba41bce0a7b023d8123c1d6e16a89296c36e44259392d828c83fc456320b529096c2afc091e0b9f075b888624c5b0bff06dc83ae41cdd322d822983b54164e0f270253812ec1b760fbb054b8385c092e370097e6c2cc46f9b0bb1105a825c2779b0af510e84af3608a60f3b04dd812ec1b76041704cb84fc2739b0d7102b283e4c1ffe0b450514846fc1fd20d730a9f844c40a16051b05ed8368c0aa60fad0df84a33608a60bb109a8825c416a60a251b0649d361ffe0d75100c8a26414960e4b02a582d2c14e60e7306b982dcc16360ddb029d828ec0a360edb050e83e4c1ffe204d04ce83e8c631a049305f682f8c2641204d87c983ffc571a041307d68721409252b8d82b283e4c1ffe0bed07168154c1b060a13079282cca631b056507c983ffc15da0fad02a98131414c6328d87fe8274a451b0a1d07c98378c1fc6248d82a983a8c1339288d850e8e5c41f25208d8229827e409f204e30b4a829e2761b0d7d04e182b0c1d860a7d0e2a4b4363c420a0b0285829cc1ae60a4b07ad8126c1e4224989b06c280416e20a31029883fc4174a0a950213812ec1e7615f1051083e02601b04df024783efc157e2965029f8132457eb32d5071282f94142a26d51b4c811fc0aca0e1d07c98114c17fe0af50eb2888647f82238106de88b64167e3f3504f782cc4416a3c7507b783d0c1b4a0a6512ea83f0c163e0b5305b78140c1ea611bf1df483e741ae60a4b0a9f83f7414b60bdb053982b14088605530c6c82f8c27293c7587c98114c756a25691b5a82c7c1f4a0b5307a98c6d41496136d0f3a829cc66920ddb07498154c1bc60f3f1ccc82ec412e131b5850e83fa417d20f5d1f244dad617522ab105f44ead61ffe0a4d0726825c41e7e04b105d882c7c17520be9098a8292a416b1d2d07bd4fcd608020565070e8114c7daa0b6f18ea83d14098a25d507b7880d4163e0fa505a982a0c1f860983079e83e7408ba283505398292c1fd20be9102c82ca41f5215b4941ac636473121054901ac80641496054b0539835cc14160f4b04e5828ac1bb60dab020c8ae524bab045307a1829946e6131d590f488ba467d13ed582b282d142a7e3be8936ac15941ffe09b3116a4cb5679aa22d59b4c811fa79ab056507ff83c4c13662e99116c82cfc532a049507c282e1413de0b1f100c8292c1c96054b0539839cc1ae60a0b07a58272c14560b1b06ed82b2c1b563179020c8ae541ede0f43057a8759444323421050e8387417fa0edd0ca283f74133a0f29088c4ae561ae20565029287e04175209e507a286e943de1299586b88159472ca0545058a8885416de2a0906b98142c09960ecb06d5811ac0ad60e3b04f28375415ea23811f0a83dbc094a1e910c3f8e48417e20e4b0d088100c08220e7304cc814d4175614909f0ac3d641e861825050c83f0c1fc20bfd074c488561b8a04250512827bc16e2146d07f88ad941ede0f4302288fb9415ea3331144c82c7c13622321025d8111c084e041707e183e64173213849f72c28041ffe0a4d072683cfc1b620b6d119082e2409760507058383dec1d760fbb04b882aec1b0e0e9707a3878242d412b6582b288ba40a4a0b1f02298759472a20b529cb2c4b9c3659296587ea83dd425ce0a0105b8815941c3a0fff182c83c4c136626b91602815141c2a0515146282c641d060dc50212828946ca209ef199282a5c1d2e099706cb82e5c09760ebb06dd83eec14f60447020b8141c13760f8707fd8e4041f860ff106de83d0c382a0f6f028c837747d120e590726812441e7e0f8115d88a1c2664b0b7107c98114c17fe0fff05a9864141fa60543020b812ec1df60547026382f1c0a4e0467052b83fc409da04b312e283dbc438a3a8107de82c6c093630a10539835cc1b36043b05ed8380c0aa60b2d0dc4497161c3a045111628eac4167121c582b283ffc7d1222e9029283934163e1351079f48b1614020451059c88c841cea052119904a3160aca0fff05b78a8241ae60dab05ed8279444320dbd116c88814167e0a4d072683cfc788a09fb06fd83fec1d760dbb053d8395c1dce0b970c488ba12788b1d65070e8114c5d0a0b0302418c18416a60f55025e815b461e22f71059a83cd414ae0557025d836ec1ef6042707b385a24089a0e710fa44ba160aca0f931242812ec082e0fc30c8283d0c1ea6119507b7492161402) (ReplayFast.packedGroup 5 0x311382b08137a42270e9304c98a23415460eef059882c3254270e611ff14c84e361e24229109c3e4c0a160b0b06b9813cc40fa3ea91f3683f6c3a713fe3821783efc4fc537e382228c28a4fc70abf15f14ef8e15d23fbc95f1c2e7c091e29c291f1c828c0aca0fff123183d9415ca0ee50f10827b414160e0b028582c2c14e60e7306b9813cc14960f5b021d838ac1676049b07ed8c1a46ac60e61026f8123c173e0abf021783cfc1f5e04451d614d58e1cc204df024782e7c157e042f079f8eb0c170a1fe5058f8c174143a0f931c3e83e8c1b46327c9231c962444d20bff1ad483c841cc20565075b8123c173e0abf07df8ac8c7e460ae904c283c5417ca0b850ff282c7c094216a9055d83aec1d0e0b47110c815941b7a36fd1d8183ce41ede0f4313704c28e7e4620a38730826fa7e4705651691826144e470e61053083eba56470bff06df83ebc137233189691c3ffc4786292307268848a524723a91f118848e1cc20f3e9f11ca88c3c42202313168e08c5b512a2385ff8d6a41b7238230574886647f7924238dc089a62704722191d8c873841f5d2023828582c2c1ae604f3024d8faa440fa0fdb114648f0e758623a91ebe8e70a6b870bff06dc836fa73870e6114e1c159417fe0dbf198c82ba47f7a0ee516864eb0e17fe0fff0526815341e423d7d16a188d0c6186331906df4c30e17fe0b6104d0858441cde0f3b04dd811ec2742176091a1c3efc16c2096e96a1c2ba456062da911d483ffc1cc216a9026484cb463a20da1059f83cec157609bb05dd812ec1d760dbb07dd83dec080e0f0707e3837ec132e0ec70b808aa0c65060b6f1504835cc0a161e211806835d45d0609ef13a68e7325d070b310b44837945afa208c9541c36f4743132839c41839e416620dc51d5a887f41edd388384f78a334163e20190525829cc14161e211d81c9d3460192b0382b28387417fe04b9079c839842d5204c909968368409420fbf06df82cfc16de0f6f079d82aec13760bbb025d83aec1b760fbb07bd8101c1e0e044707cb8141c1d0e0b4707e3837ec132e0ec70b80887f41b8a1d0114668a5744df921fd85b88114c475a0a949b7eca5741c3926fd85b88114c579228fd052882894084a0b5307f8836c42f8128fd85b88114c152a0a65023282d4c579a0ff1054184594535a15109ebec36e45b512d7d870e8df341d520a7905ee82be262fb1ce1164c485f60aca267d04d783a141add267d82b282614150a0a1e993ec26740aa61bb105994b1f6635a09fe9a3ecc6b41eed247d98d6837fa70fb049b056d8ea040925207d824d8c5b27f7b056507ff83f547b7a09b302178cef617fe35ed06df4f6f60aca0bff07ff8967412ea0d7506df810bc156e0f0f05cf83efc157e09bf026f83adc091e35ed06dc83c4c130a04c9110c84b9c1b7a3a3d11c0875940aca132d0b5483c84157609bb15fa83aec1b7604b9079c82d1c1bf60b6f07b783d0c41593a3d82b2828741f260be507c282e145a3a09ef058f83d6c09b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3a738574891cc64e729531a398bd4c78a6053e9a39c89a44331247391348c14c6b85287386dc8a54c1e2638329fd9c15941f120ae50772878841416050b0539835cc14960f5b024d8fea4414623a91b9982ba44b12295311348c14c6b8628b317a983bd425ce295307908a82445a528b382b283ffc52a609b307908f0626e67262d0ba8839844266056507ff8a54c1366226917a98c4cc57c6046e9899c89a476d12133913483bd464652e339851811ba6c6720d31869498ce161e0af5190983d7a64673b69190983eba78670af5190983c3a68670af51909814fa70670f7513e98275c15ee0dcf05178d54c1f9d27d38cd0889a40aca3ed3078282614090a0a6106eb83bdc42fa0a6f1fa9836ba7da70f211c34839841d6e048f1db48f34c1f5d22d3939882dba79a7056506da8c03409720b6f02648d74261a7321306cf4834e13ea0d9e9fa9c132447a12f5387ff839341ebe04bf055b8367c1d7e0fcf1029814fa6aa72a991d868c5f272a73053075f4a54e58a62da912c4891f458fa33bd18d6838fc0a9e0f7f05af8c66278a73be307d74b14e14020bff05c08d1f41ced2853825f8c14e13ea32129029c15941ffe09b311f18c1a45b520db91051828040aca0e1d150983654172a0455076f8944c15ca1e2105058142c16160a7306b9813cc1eb6049b07ed8c24c15be22130fa84c24e1e9a2f131d4089c8a5e270e9304c98844c1dc62d9d02b38147c09760bb105b383e324a27311305d78398477c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f0b1d8583b5c09ee0bcf07578dfca51170e230527810fc58153f0b87db8363c1bbe0eff1bf94ec2e44d2386914858b42c4c662c0a9685c89a470d20e4f182982efa521722691c348154478653e0b91348e1a415fa047705c782cbc08be0aff1ca94f02e60d22c0b9234889a470d237f307ab83b5c1f6e0d77182982ada6fe7386915f9838bc51e52bf39c348fea46be60b7f1fd98fdca6be738691479889a470d20d7f1429487ce17fe0ac904eb82bdc1d9e0a2f029783cbc155e30f307e74b3ce1f3e0a5f072f889a46c6528f39fd9883ca61e722691829483ce4b123f739fd488ea44146056507ff8a54c1366226914398e9cc52e60f1504dc8b8ca52e7056507ff8a54c1366226919398df8c6865) (ReplayFast.packedGroup 1 0xbff1c348d62c1c8a0b3707078273c59e5358b85ff887cc6b523e0b1d4589a2c09ae04b705bb8f02a4d17288b11454ea2e141e0e9f02af8f02a4517)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 36 ||| neg 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 137, 145, 153, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 68 ||| neg 72 ||| neg 76 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 72 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h72, h137, h145, h153, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

end Packed32Bank.L5Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L5Proof : Packed32Bank.R1.H2 := by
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
  have result := Packed32Bank.L5Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L5Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L5Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b68 b72 b76 b96 b103


namespace Packed32Bank.L6Data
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

end Packed32Bank.L6Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L6Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L6Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L6Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L6Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main (Packed32Bank.R4.main (Packed32Bank.R5.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof) Packed32Bank.L5Proof) Packed32Bank.L6Proof)

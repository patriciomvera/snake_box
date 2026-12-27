import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,true),(35,false,false),(41,true,true),(7,true,false),(0,true,true),(41,false,false),(0,false,true),(12,false,true),(31,true,true),(6,false,true),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,false),(35,false,false),(41,true,true),(7,true,false),(0,true,true),(41,false,false),(0,false,true),(12,false,true),(31,true,true),(6,false,true),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(1,true,true),(48,true,true),(35,false,false),(41,true,true),(7,true,false),(0,true,true),(41,false,false),(0,false,true),(12,false,true),(31,true,true),(6,false,true),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(1,true,false),(48,true,true),(35,false,false),(41,true,true),(7,true,false),(0,true,true),(41,false,false),(0,false,true),(12,false,true),(31,true,true),(6,false,true),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (1 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 1275109379)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40134925950983))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 92919001391241)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863536647)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 99516339658901) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47832447000599)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 101715094446217)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 103915996881045)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 105015642742935) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592289) (leaf 8657575999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (.fork (leaf 136616439954784637960077444) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 1712209) (leaf 44535523156041)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 135804653084887) (.fork (leaf 122610110881943) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509721) (leaf 142662397308512430324252824)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 143871470702081848601379020)) (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025179345) (.fork (leaf 141302345490641) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238713))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 4235779)) (.fork (leaf 4268551) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210959) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4292929))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4325717))) (.fork (leaf 4342101) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4276581)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4227433) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4538767) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4555247) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))))) (.fork (.fork (.fork (leaf 113) (leaf 97)) (.fork (leaf 1275125763) (.fork (leaf 638797008801739530532833755139) (leaf 12644987756547)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 79790579942186610048679940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 118482109776547054372307076)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 1318945) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 92487031319405306755432466)) (.fork (leaf 64324987297813) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738356211743) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 4362592317) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56630151012359) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 44535388921925) (leaf 51132727140365))) (.fork (leaf 59928551661581) (.fork (leaf 65426781003847) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 48934106505241)) (.fork (leaf 68725718491165) (.fork (leaf 105785658228184424664186910) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 15772459235))) (.fork (leaf 55531981545509) (.fork (leaf 108203214782563847118569510) (leaf 141303419363561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104664461493)) (.fork (leaf 66528440295513) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 70927023825015))) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4358437) (.fork (leaf 4292911) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4211031)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260207) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4473225) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456951) (leaf 745491)) (.fork (leaf 95668786282536) (.fork (leaf 100067235512366) (leaf 16308879406)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (leaf 16308944950) (.fork (leaf 1990875) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 58] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 49 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 4 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 13 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨(m.bitC 40 1 1 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩, ⟨(m.bitC 53 1 3 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 4 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩, ⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩, ⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨extraU0, extraU1⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.sepC 15 (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 3 0 0 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 1 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 22 0 26 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x9dc01dd0f6e83b701b7435bb056e016e8737419b809bb8237003743eba0f5c075d86d702d7406ba1d5c0d5de055c095d00ae879703976065c1a5d052e809707177062e022e8217400b83f3b07ce03ce86e741738073be1d9c0d9d02ce8267006743d3b074e034e86a741538053b872703274093a089c009d87c703c740e3a1b1c0b1de031c1d1d068e814702476011c1e1d070e818702877010e0e0e830740838103b000e0ff683fb40fd837dbf05f601f6877b41bd80bda09ed807b07bb41dda06ec1aedc15d805da1ced06760276c11d801da1f6d07b603b6f0db605b680db43ad81adb02b604b6805b43cd81cdb819b069b414da026c1c6d831b011b410da006c1fadf07d603d686eb41758075b0ed606d6816b41358035b87ab03ab40d5a1aac0aad80ab072b4195a04ac08ade00ac1f2d079681cb06cb60b2c032d0e96834b014b704960096878b41c580c5b05160116870b41858085bf820b000b43f9a0fcc07cd0de6c1798079a1dcd06e602e6e09cc01cd0f6683b301b361acc0acd0166873303337813302334019a1f4c0f4d81d306d34169a034c1d4dc1a980a9a094d00a60f26c1c980c9a1a4d05260126f871303134089a084c004d87e303e340f1a1b8c0b8dc07183b1a0d8d02c604c6c03183d1a0e8d03460d46f05460146872341918091b0446004687c341e180e1b86c302c34061a1d0c0d0d814302434021a1e0c0e0df818302834041a1c0c0c0d0206c1018001a1ff507fa03fae1bf40bf501fa877d037d605f409f500fa87bd03bd781bd06bd415ea02f41cf5833d013d411ea00f41f75c1ee80eea1b7505ba01bac3ae81aea057504ba00baf879d039d40cea1a740a75809d071d418ea04740875c00e83f6a0fb503da0ddac1768076a1db506da02daf04da00da87ad41d680d6b0d5a055a80ad43968196b812d022d4016a1f340f3581cd06cd4166a03341d35fe0d340535049a804d078d41c6b031a0d1a828d40468386b830d010d4106a00341fd583f501f5437aa0bd403d5e1dd40dd502ea8275007561ed40ed5036a86b502b57016a0e6a8335409a811ab006a0faa83d540ea836abe0b5403550eaa835501556095401550f2a8395019570d2a052a8095438a818ab022a042a801543f281f2bc0f28372a0b9501ca0ecac1b280b2a099500ca0f4ae0e9406950d4a82a500a561c940c95024a822500257e1f140f15038a86c502c54062b0e8a068a814541228022b8785038540c2a0a140215870503054082a08140015e1fe40fe503f286f902f9603e41de506f281790279700f20f7283b940dc835cb057201728739419c809cbe08e400e50fb283d901d961b640b6501b287590359702b204b2805943cc81ccb03320d328299404c838cbc18c808ca086500320fd2c1f480f4a1ba505d201d2e1da40da502d28269006961ea40ea5035286a902a97f01520e52832940948114a00a587c903c940e4a1b240b25c06483a4a0d2502920492c02483c4a0e2503120512f01120e12830940848104b00120fe283f140f88378b82f100f143b8a0dc405c58271007143d8a0ec406c5f0d62056280b143988198b02620462803143e881e8b81d106d14168a03441d45835101514128a01441e45e0e4406450d228291009161c440c4502228211001170fc207c281e143708170b01c20ec2836140b08130bf00c20f4283a140d08350a0a8580a107214190a04840885c01083e0a0f0503820d82c1608060a1d0506820282f04820082878141c080c0b05020102870141808080b8201000143ff20ff807f986fe02fe407f21df80df9f02fc04fc807e43df01df3037c0d7c82be405f039f3833e013e411f200f81f7983de01de436f20b780379e1d780d7902bc825e005e61e780e79033c869e029e7013c0e3c831e408f010f3003c0fdc83ee40f703773fe0bb803b90edc836e016e4137300dc0f5c83ae40d70357382ae00ae439720cb804b9822e002e43e720f380739e1b380b39019c874e034e605380939009c878e038e7031c0d1c828e404703873061c021c820e400703fb3e0fd807d90dec82f600f643bb306ec02ec8276403b03db383b601b6435b20ad802d987360336409b208d800d9e1f580f5903ac86d602d6603581d5906ac81560256700ac0f2c839640cb034b3052c012c8716418b008b3f042c002c87e641f300f321b9982e600e643b320d980599c133003321e99074c034cc3530153202990e4c064cf024c044c802643e301e33038c0d8c82c6406303a33834601464123201181e19838601864143202181c19f060c020c8206400303fd307f403f486fa417d007d3877a037a40bd209e801e987ba03ba40dd21ae80ae9e02e81ce90674813a023a600e81f6907b481da06da705b401b4875a41ad00ad304b400b4879a41cd00cd3f869a029a404d21c680c690234c10d000d21fa907d403d4e1ba80ba901d4876a036a605a809a900d487aa03aa781aa06aa4155202a81ca9832a012a4115200a81f29c1e500e521b2905940194c3a501a52052904940094f878a038a40c520a280229870a030a4085208280029c3f901f9207c90de405e4c07903b920dc902e404e4f00e40f6483b240d9035930564016487324199009938232003243e920f48074986d202d2406921d480d49f81520252402921e480e490324c3490149202490e240624e04480849002487e203e2607881b8905c480e207627836201624131201881e8983a201a2435120a880289c39101912048904440044c3e101e1207090d840584f80c2074241a12050809098042078241c1206080a09c041038120c0902040404c00103fe20ff103f80df8f05f801f8877c41be00be304f800f887bc41de00de386bc02bc405e21cf00cf1813c023c401e21f700f71fe07701b7105b880dc075c41ae302b804b8805c43ce01ce3819c069c414e202701c71831c011c410e200701fb1e0fb007b10dd882ec00ec61db00db102d8826c006c70f58075881ac43560156301580e58832c409601163e00b01f31079881cc06cc60b3003310e98834c014c704980098878c41c600c6305180118870c418600863c106000621fd107e803e8c37a017a203d10ee806e8e05d009d100e887b403b4606d01ad1056880b407347e0cd004d10468803407d441ea303a80da882d4406a03aa383540154412a201501e5183940194434a20a500251e1c500c5102288214001461f900f9103c886e402e4701c80ec8836440b20132300c80f4883a440d203523e0a9002910e48832401246089000910f8883c401c470d88058880c443a201a2302880488804443c201c23c0c20142202110e080608c0820102200110ff007f0e07e01be105f080f8077860de005e104f0807807b87f0770037086b8415c005c21ce183380138411c200e01f61c1ec00ec21b6105b001b0c3ac01ac2056104b000b0f0f3007308198434c014c301300e308318408c010c3801807e841f4207a01ba182e800e843b420da005a1f04d000d087a841d400d430d50055080a843940194381280228401421f200f2181c806c84164203201d21e0d20052104908048078860e2006210510808807087061002108208400403f8307e003e086f0417800783f0ee006e081704138003821ec183b001b0435820ac002c1c3980198204c104600060c3e801e8207410da005a0f01a00ea0835040a80128300a00f20839040c80348382900090438820c4004418210001043f020f800781f0dc005c080e043b001b0302c004c0806043d001d0381a006a04150202801c81832001204110200801f01e0f0007010d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21298b3a879543da92e2986568328c1406302906014a8a619460a351114ca3242e593c29851a836ac5e9217aa9214c28d45d92082b11a44c0a6182616e30f5282df46f930bbd04f649f263eea090c9de4c32b43f3a0ad499e4c59a4183123c98bff87ffc58921ef11c6487dfc11fe17611b648fb2610562ec98fe58a2c26d933a7116288eb2618f617810b9582caa45931e070683820ac3c5629f11d384e326149230c89464c284c2e9930c999248cd2410562b8897a4c28ac1a561f3b04dd8ad262e9a172c99a4c28d4469308ab04d5821ac3cd6175b0f0882ec42ec20949053085e0412a2162b0b92878ac526132498675889263c56162b14584b1267fe2228912788f6247712082b0435879ac55e230b113c4c254417613b898fb58ae263c0e390105468f3c27b1317ff0fff87dfc11fe35f10b048abc410563bf11eb88784414361f09069582dac17612289865685ffc3ffe2ef11c808a4243efe08ff1d7887f2c1656082b0b9587fac18f62c510b8c82c6414060c03048e8597413d9290991048582468120bab0bd5878ac1a560d6b04dd82a3443e122098fb5820ac135634098f0885b04151a221112a88bbc472013ff1857d8d0c410561fcb1d784efc613560bab19f8c20ac3c560bbb060d8f5c26be30ceb1bd8878ac53e31fbb16284c7c61426172c90f8c31c4191208ac9778c341c3c56162b1d78c5b042f012af184d5879ac6ba122f184c98298a79e3087106b5878ac5aa124f185dd87eec10561e2b04d5879ac19d62dd09bb8c31ec2e560b2b16404adc6143a161299b8c2f4415d20a849eb8cb14469020b189ab8c86443d75257184d582eac52e3082b0f1587f2c18362e71858c8d9c615d217809338c7a443e613a71851a822ac13561feb0bad878441632171904a4892042c560a610f1582564526137b18fb5833ac10561e2b0ff5858ac7b632481058c4b6c64ba235b1861082f524b6316cb04e58294c3ca6178b06c5831b42d7a081c9358c784411c232111958c7c242f020bb10fe58d2c610561e6a9258c23a43cc938b1863287c52516317610bc04c2c6146a08ab04d5879ac3fd61e1105d887c242c120a610675826a43c561e190b158920252630d071c8087c5242631e1106b5878ac1755363184c5831b24c6317ff111885ee410f21f4e9118c5ffc13ce1fb90fd34d0c63df61e2b06b582ec4112209a1057d87bec2bf6082b0f1585cac3ed60d6b0fd58b7462c1235d19d0882ec24ba308a304f982fcc14a609530f4585b2c199633910b518c14255a3175d06364cb462c9a0a629168c308c12a60cca9668c784413560dab0415828ac3ed609eb04c4858225ea3165304654dd4617060c6c93a8c22d43daa0c0b19a8c594c2be52351854c87d627aa31f1906ec4b54617561ebb19a0495462c1223410f8487aec43220c709f28c2aec434216089b28c7cb44ca31ebb04dd878ac1a560d6b0bd58984258a30cad0eee87f7413d9385186568a2441945305184c98288c2c460b431bc8c5a0c18d927918b718ee461b7a09ec95c8cd4441959339184518964414c61e0304818308a4b231e9304a18288a53230a2b047d85bf243231e2b06b54fa461b7a16e29748c582c3c160a530b29827cc13161ed51e48c5d7459230cdd06364d24617c61e1d063e4e2465a2217809448c9c4413da0c5d05be8348c17c616e29388c32b419461e1d06de8348c162616e29688c5b04176135118bee8577413d9391184d8822243e2931119190836ca42231e110f8485e046c2316c10bd84984618e23a118f8487842542316c11908c5824442317811e08c33ac3c56162a9a08c2eec3f76082b0f15826ac3cd60ceb0f08831c43e1216089df0c2eec3f76082b0f1582aec5d42172c9af0c21842c1125e184018300c183a0c7c98f0c2bec2bf6082b0b9587dac3f5616090b448784265c308990fcc48b861946294119304b38673022d8110208a304698229211a908918410f23d611d3049d8619721fd89db0c7dac3ef61609067085bf27ac30a710b4f821fc2de1256186568328c3e7a08bd0401485862bf632c10b9585a243f561e109d30c8184151a1f2c9930c28d41356173b0f0885a242e992461853885ffc1b3e167f0b784818614e227a10b788331c774127a186138ee86151a1ecd0b66822b45d421e2b0b158fa8456423a21057d8868610561f6a9f50c78842f012ea18651833ac1a0e23809d50c25342dc52aa184568280c18063ca184098224c2dc534a184f9857cc14a616530b058302c2d6a09351b90c29f4558127218b058ec8614a6080a9590c2a345a4133218f158306a46430a5304394f4866c4216b49690cf88411593521853882bdc181e16f09490c29c4183e175f0b784f88650423a209710c5e0c3f5d36218b058294c13e53a21865187b342d9a160904a685a242dc61e1113808781a504308eb067585bac14561e2b0b95823ec2c56170711e04cf06102616e291e0c32b4194616cd0b718204c1406080305ce88c042df93ec1865187dac3c0e16091d60c2f342dc52ac1865e8200a65830afb1160c20ac3ed62cc186a48582269830a710f4b8255c2de128c185388799c11ce16f09fa0c2eec3f76082b0f15826ac19d633418f0888d063e5a08ad06a485a242c1125418fca825544281294184158c5063c0e16e290a0c29c4748216f10fdf825fc18d93a41854f85e7c18d93241865685c7412aa09ed05da8307414fa08029420c2a34159a1f2c9020c29c43d1a171f0b784de061946172d063a823f415c223818b718f606129a160896c0c29c43f3e0d7f0b784e60614e209c50f8f85bc243030a71061f8787c2de1368185388347c3e7e16f09540c29c4103e0d5f0b784f2062cea0dd49640c23842f0134818fe5892063d8217809c40c32b415d216e90bc0827b45e030b2b0b95831ea4e03082b04d54ec062eb62b01841587f2c46031f610bc04f40614e21fff044f82efc2de13901865185ffc3ffe22010fbf823fc15fe0c9f0bdf8364c2f2616e29100c328c2ffe0b930fc98314c17fe0b9f0f3f87bfc2dc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d58f66858224dab0ca30fff89c54193e0d6304b387e3c10de0aef05468835461ab1edd048f48356123e375512aa4bd562fa217809baac5b045df208ad1194820ac64c12355865682ef41406161d046c495562cc2215514aac2b3462ab08e11f7c48556163e1675106287f2c452a1e1106d085e043ec237950b978293414d208ad0f5d878ac408a0d6b0b4885ec26f2b1f610b9782ae414d20da504548215414421fe90b9987ccc15660a530b298354c10e60c0b0bf9820e41a6a0ab506ea48a56146a0dab0bd5828ac1a561f3b04dd8c2562e9a08ac904ac5e0c2f2a38f90628827d24e2b0ca30bff87ffc146a21150f7f8258c3efe251592b085bec13f632c117a4484562ffe1fff150a823fc13ce3fa512624a856195a0ca30fff887942cda0d6d05b182bfc5fca1de6980ac2aec10561f6b14624bf96151a28c50fb5823ac10560a2b055d859ec15f608fb0b1e8300c74b228410b7e487963ffe20650f538799c11ce0ae70f4387e9c2cce0a670bb387b7461c924e58f248582271cb08130ba64a39667820a029872cb994151a3a650b04836243d9a1f2d055d87aec10561e2b0fe5835ac2f6216910bc087b8418ce0a691e124b99615620dd10b048e9963ed6082b055d822b450820a4d0fb3859d42f2a170d0bc18d69240cb2fa51a924fe9614922a1097d2c37442fa2321093d2c37442c113ba58b95857ea574b0a530b298242c11162da58bba833d26b4b0c510510827d43faa33510445486964a720a629f52c5ae416522e989b52cba44176926a58451824f4167a0abf0bca859d4126a272106da492962d160d530fb94a296192a0a950b4a8797c2e1a16751a5087b52764b17330f998294c2ca616b305d98cb826a4b1fff166283434498a0d4f05f782dbc628a1fff0b1f8e7142c123ec91de2488966c420bb49e12c29c411522045051082e84103216f11012c8a642e653fc586568300c14061f7d1dc84ef163ffe09ab0f35878442f620ce106d085a44658939c58fff87dac105609ab0f35878442f620da10b488e964658b34c50b5748b162f0617951d7c4b316498a2b449a62c29a4408924c585468c314518b27450b044c3163ed620c58415821ac3cd609510bd849d161a9217611f7c4ad163ffe177f067f8227c177e0d4f05f782dbc428a31458f6e858fa428b1fff15c2858243ed6082b04d5879ac3c2229390bd8836842d223a590b57829a42c7e20458454821541442081910fc87902770b16530ba94ae163ffe163f06568328c3ffe2ec90415826ac15f61e11149c8598415c20d490bb0833841b420cbf184c859d42f020c2b0b1582cac14561e2b0b958276c12760d07063d8a4143c1a16431f0287b8c2dc60b130b618df241005290586568ef244df20ad49f02cc8145c0b0855051087f524c0b1e9305314e8163f820d550bea4c816114609f305f98294c12a616cb06658298c600b1e9305114801610aa21289ffcc78ac3f752ff986018dfe6140627f98bde82ef457f316e305be827b247f31733052985acc10e63d5092fcc20ac157539f990948593a53f31e41050c887e64dd217529f7cc7cb45df33329055d4dbe617a616f0937cc297418053af985388f6e471f224f90b78834443e2216f4927cc793476f138f98f858222c14a616530b658232c637137798f4988bc24ef3082b0fe54ede62f06085104fa4cde61946082506128317c3f1e0cc51cbcc7c5452f3175b19f88236a42f31efb199082c625cf309e505114d9e658a23e18933cc7dac19d6082b0f1587fac2c561fbb1a3ccb1445ce124798bc087f2c18560b2b0415828ac2e561feb0b55831ec3bc22c510fb482c627b730bd306198294c1aa61f4b05e58c6e64a72339090dcc7f2c3ed6178104f0858224d7338b90fa58232c14a616530f4585d4c18da0aa90f204e2e611462591129c8298c503209cb0f208794c15520d8b06364cce63e961622919cc5d6c2e760abb151487c524a7309930f418588a52733d990bca82a343ffe0aff064f82b9c44720d4f191cc3314479122398f6e8591470712c398529821cc1071243990d0879aa70731fff051a82bfc193e0ae70f08836846eb20b6f0fa28a4a42c123ff11358893c43ed608eb067585bac10560a2b0f1585cac1156175b06ad824ec197608fb0b15828ec2e0e390105308e9642f02172504e08b9a26eb31e7912ac82d14525216090fb5820ac10d61e6b13c4495663ffe0bef0fff8da6474b216af055c829a414420c189d2cc33843ec23210992cc7ffc3de215f113f4826143e8a0cc51a4c8784410c20da11c4c8f664151a0d4f0f6e8d66267331fff05468583a7b330a8d16ccc7ffc2c7d35998fff85e54151a0c2f0b5c82ca46d322e998510828626d331f330b2985d4c68312a99852987a2a653309f3114cc294c17a53c9985598354c2fe534998fff82a3415cd38998fff82a3416dd30998fff830bc2d5e0bef0f1285ae416520da5053487fa42e661f3305298594c10e60bb3041c8dc843cb13e1986568328c14060c030bbe823f44f213219960c87e6244331e591e0ccdba43e652c1998888376268330a210454831443c81281985a985d4c14a616530b658232c672127e985468f3a277d30a530fa54afa6195a0ca316288280c1806177d04f6836f4123a16e30b8c8781c10561fea9b74c594c176526e98b2987cca75d32c51058c8b9c4496122e9846d87c5279d31fff057f82b9c3c223ff113588abc449e21f0905448cac410560bb104e087d8412b6083b0f1d822ec3ef61e0706b58e4043c5608db1734c7c5444d232689334cae441406385106014c9a658d227c89134c328c1526082c9634c32b475520ca29234c32b4194634111e948582449521e111f9489ac4151232b104388abc413821f6106b5820ac3c56095b0f1d87dec3c0e08db0f0687c5475531f130b7187994138609ed0b7e836f4100524a985d58aca43c5617d106b5821c27e531e111d7887c243f9634b106384aca613563329841588ca63f9617809e94c7dac10561e6b043885b04442129298f78837444851) (ReplayFast.packedGroup 6 0x8930f788ba8255473cfd0f3c8a7743dba0c569651cb974194534a397218ff0c11220c9105488202418120ad7054082fc4192e0b450fd8879ac1ad6082b0f1582aac2f361e07046d87aec3df61f2d04568b08c19460c850f8a85c4c78470a130b714b08e19460a930bd285b8c2fc20813043a8200a7f870ca310418cd0c6d860825061282bbc168a1f150bad8236c10561e2b0fe5835ac7d4208711761c2f442f0136c392a182c847d421fcb0b15820ac3c560abb057d833ac3e5a08ad12b08e20c7e8716091dfe82d24102a0b450b628913266870ca30fc6877bc115a0b4514814950e6472242d18a14a50e2d1227fc98a1ceff4168a16c5138a4b90e3ff22583064a82a542d2a1797050f82d7c2dbe2083144185f047d420a5f0fe5820ac15760afb0f96822b450821f4d05268797c2cea34a11e404960e5cfa3cfd1041835bc2ede086f144182c847d421fcb0b15820ac3c560abb0f96822b4403a38838f788e7325107323912168819241070ca3051a87d1452061f2d045682134420615f106b18d9f43eb60a2b0f9d85d3252070abb13ce87aea42070ca31dfe8a5343e4a1f2d045685a24129a27fd1f5087f2c2c56082b0f1585d6c15f60d070f8a89584152616e293fec84c443e13bfd980a87cb4115a2dfd1f508f0725bfb0ca30fe5858ac10561e2b0bad82bec19d60d0712b085824179a0b490b7188bf614261f149e7ec328c11220c9105488202418120ad7044b87d143f621e6b04b5835ac10560a2b0f158781c17361ebb0f96822b466da317d86518284c2fc61df8973ec79e468f9367d865182094184a1f14953ec20ac3c561fcb06b58f67258fb29290b044d1f619460bc314de87e341aae1df1045682aec2d761ebb0415828ac3c561fcb0635835ac7d42178104a88d842537b2e3d0be487f24182e0cf70ffb8343c191e3cbd191c890b442393cbd845185f0416423ea1043b857dc3f96162b040c820ac3c561733065982aec14a609530f96822b42d960ccb100e87bc45d421e130b86886925c7b295d14ee888f4133e1f8f191ec2c8466f1223d91ee8a534115a0a4d121682c84119e16170f278293c2f06170d0bca89b344ba228411cfc48f76602a1f2d04568e7741642201c9ceecc8e4423929dd84488324410120ad70540827c417e21e17066282c8468620c710f35825ac1ad60b6b0415828ac3c560d2b055582eec3c0e1e5b046d8286c58a22e291f0c87c54163209390bf04a57617d231ed1a2e8315c58b92e5d8f35835ac10561e2b0f0387aec3df62aa10f964b176123e211c9a2ec328c5b3a082506128265c489a1f150bad8236c4f3b082b0f1587f2c1ad63ea11ececebc410e12d9d8651884741222089106488255c15ae0bd70bc185c3446da0a4d0b26822b4157616bb0f5d826ec10560a2b0f15834ac17761e0705438221c1ad609fb0fd882f94102a311d1f528345c59ea16e30b668b4b2623b2f2d0451484765c3a30150f964b8764c3a3015045649876403a216112b08d074102a3c1d94948f4a42c11341d980e858247a520be512264c0763c923524900ec328c146a17c10f108fa843f96162b0415878ac2e760ceb0ba68582414260b491a464c7b63de209f10af88a5343e5a08ad0f4482534405a28ed06518f5b442c20a9312b088b8251db0ca31f5087f2c2c56082b0f1582bec1a0e256119b6c5b342dc5236d8bc18e9b27adb242d0f538359c11ce1ee70af38f6b42d9a2a6d1736c29346cdb17830b868e9b62f2a342c9536c228c194608ad055d85aec1376082b0515834ac17761e070443827ec2dc61ee3167a8219c2f06170d1f964f6b63e5a0abb0b5d826ec10560a2b069582eec3c0e0a870443827ec11460ca30bc185c342f2a342d0526859345a5a16e3167a8219c7e5b3ea51796c5ccc19660a5304a985b2c1996232d85318f4b63d2616229696c32b411461e13053185b2c13960a530f2987d2c1b160c230b2185d0c2d260c6d05be857b413d9342d904a89b32485b294d1c16c7cb4115a094d14e6480b62ece294d13e64bf3610561fcb1f5049f363e5a08ad04a685cfc539a3ea1049f858ac3c5639cd8b668ba82539b216119308958410561f6b1d104db362ca61eca9366c228c419a25390b1187a4c14c616cb04e58294c3ca61f0b05858b692419b1f4b15d28232a5e9b17ff0eff87c3c1b3e09df0b3f8279c2fde0d3f051082a34449a294d855d87aec1376082b0f15834ac3f960d6b0bd58fa844221224d8bff85c345082258d0f5f491362ffe1fff136a85f041b62398d05cf823fc13ce3ea10fe5858ac10561e2b055d833ac4419258d8b3a8d8d2731b0ca30fff828d4791a1e63057f8779c7d421fcb04158ca362e760abb184a4f2361982348c9646c86841575348d8fff88f547d421fcb0615858ac1656082b0515878ac2e560b1b055d82bec2d5617eb054d833ac1a0e0c7b12b0898341a9e1f8f11064d83616ba0a029306c7ffc781a0b6f0437888366daa1f2c9e06c7ffc7eea177f051382d5c2c1e089f064f82efc17de163f0b0487b741b120a710fff8598474b216af055c829a41b4a0c190b998294c17a616b3043985bc41bb21f190b4c87e8461312cf5865685ef42c260803050182874173a09ec9fbac328c3e5a08ad0fa68293472ea0b5d06018280c11260813186a85b8a72eb267510ba87a7c6da92175973a833dc6da92e7596608231c54e92675852f8a10451492a7586568328c6daa09c505128217c2fe2091f142082c7c2cea16610ff085f843db22ab51f1a87ce43efa1efd04f682b642bda09cf0b5c82ca41432173305298582c3d16324106364aad6195a0c03050187df4197a09ed11aa8273c516b1e250b5c82ca4143217330f998294c2ca616b305d98226410b13d358b9987ccc14a616530f458302c18da1f95045a4f8d6195a085d0af44d8d6686a099304c18588c1996095305f98b0d610aa1fd49a1ac228c7c0a0d430ba18298c2d9609cb05298794c13e60d8b0fea87e5418d923d58fff8259c15ce1fa7053385d9c3dba3329055d87cb474ca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb09dfdcd56c3de21e09177d8245472021e070683820ac3c56162b1f508bbc455e12efb91f98aeec637638fb057d857ec1056172b0fe587eac7d4229ba9c7dc32b419461fff1ded8300c10060cbd060e858fc13da171d1335830bc194a17bd163d8fa841b621fcb0b15820ac3c561deb058d85d6c12f6091b06838d2ac3e292c7b8f08826ac1b56082b051587f2c2c360beb0b8d85e043ec21fa911a84aeee17760c7b1d64820ac2e561e2104d582cac53773af1192c4c6ee5bb62abb0afd8ffc42e560ab10fd58c96255770cad065187ffc77b61e1104d5836ac10560a2b0f0385c6c110e2d3b06178dfe476770cad05ce87bf413da161d15c54b4ee195a08a3065187ffc3c4a16b905948f8ac2e661f3305298594c2d960bb30bd087964197a1ebd05018298c173a1e130b1f827b42dc6329319ad8adc277b71fff172582184185e338b1f154b76e19461fff1f50836c43d621fcb0b15858fc10561e2b0f7585d6c15f61f0706838ca4c3e2a0c930b7187b8c66b60989167a8b92c185e0cbd1f158584c1506311c99adc29342f0617950afa89b326ab71fff1b758d26c7d421e210fe5830ac2c56092b0595858fc10560a2b0f15834ac2e560b1b0b2d82bec2fd61f9b047d833ac12360d0704cd831ec2c123901053c8ba6c185e3e2b055982b841aa60cbf0bf9859d458692e9b865687ffc74b20ae1054c832fc40362beb05ce827a269371fff051a892ac105608ab04d582c6c2cb60afb0f088f2ac3c56162b0f4d8216c3f760a7918758bbac11d60aeb0b75828ac1a56172b047d8346c2e0e17810fb087b0411c20a61054c832fc40362beb0b1f4806e195a0ca317148280c46aa17bd15fc4afae195a0ca30fff82e7413da16fd12c688d5416260c9305f78205411092eeb90558b1f26dd72a6b1255820ac15f63cab0f15858ac3d36085b0fdd829e44ed630eb848a8e40458fa17070b9585baa4ed70cad0fff8300c10060c1d0b1f827b410ba179d0bc0823842d820cbf12c682fbc168a0a849335c5ae41652244a9535c32b43ffe3ea10fe5830ac2c56092b0595858fc10560a2b0f15834ac2e560afb0fcd833ac1a0e099b063d8582472020a7906018200c183a09ed042e85e7415c20a4904a4832fc3d0a258d05f74f2ae19d60d0714554d2ae5b2616e29255c7dac3c0e28ab963e8e404415716c505a2884525e570ab919e44dcae3c860a629395cd8ac13221f490f9885b4c13a60a5304a987a2c19663a2a9495c7ffc14ea2c350b1f4f8ae2d720b29050c4d8ae6d9622cb1d15cc8ac4f960c6c9915c32a414321ee50bb282e0c2c4608cb0b29835cc17221f789fe5c33842c112fcb8fc887cc26f97099d051149f2e11520b91050c820642dca176504b487cc42da61ed314e5c294c2ca60a7306b9831e412f136cb8b99832cc14a6095305c88ac2a45971e8b06c58294c3ca616d30fe98f4042e920b910f984fd2e195a1fff0af6832a413da0a190fbe88d2e157216ae9ea5c25542fa92d4b855c879a41831254b855c8e52e11520a1894a5c2074119616530fc54f92e3c4a2c4a9725c7ffc1b4208610617878942d720b29110c8286258970b290f2c4d12e2cea3a049225c28642e661f3305298594c3d161f8b063682e0c3f2a081c95c5c32942db1338b8f5e85e0c62393d8b86568280c1a32091d04344e62e19463fc518c5c33f42dc5218b861e82b1460160c03050185e043d820b190ff58286c10560d2b05dd8781c140e38509845c2e4410aa1fd504f982fcc14a609531585c2f4c13a63d010ba487cc25a1708a30f1285ae416520a190b9987ccc14a61653053985b2c1ae60c7905318260c1af13c0b866085c8258170cc10bc04d02e16a2240b8ba485cc270170ac30b714a02e124217809805c7f2c2c560b2b0415878ac2e5608070683831ec4cd123f393798293443e52df386568300c10061693060e85b0c13d921f38fff8d9b42c7d2ef3857d8bf3463c126f38fff8d2cc10561fcb045d82eec3c0e3ea1191c8353c76e61efb0afd878ac2e560d6b0fd58844276e71fff0b1f8e9cc48d236730638835ac3c560bab046d8b2043c2222691739c2a243e2936738f84892a43c213a73845182054168a2bb30f0985c342f06236d0b268298c623a08a9051085b2c14320a530f728cce257670ca30b7187b8c75661fff0f84878442e1a178306d58c47414563ea504438b3d4185d3ab396688368410c217810b3087d84613134b386568328c3ffe09ab0f3587bac3bd60b1b0bad825ec15f61f071f698784464720da1043087c241512166106a7830bc18e217b10f1285ae416520be505a28ebc45de230990615858ac16561ed90515878ac2e563b25054d8246c18f61fe9064c831a43e720cfd0fbe85b8c13da3fc5050e836f42c253ed385388228c19461fff0be082c847d420d4f0b1f858ac16561e2b0b958246c1a0e0c7b19498944c3e2a2d9304d285b8c3dc62cf50617878942d720b29050c85ccc3e6608b306598294c2ca61e5304a982f4c14e608f30f4585b2c1ae60cf306658f40414c61e930af282e2457260c790bc1835e257270d43048287f0c12d2375096c9c32b419460a350b318324c14ca0c03040182a64183a1fa9063e821843eb1329384518328c3ffe16a5065285b8c185e1e130b5c82ca41432173306598294c12a616cb06658298c132609830b868588a4a270a71045187ffc102a0b450b5882fbc3dba2e6d04c48368410c20c2f0f1285ae416520a190b9987ccc764a0a530b2987b641b4a0a6905e9823cc2d960bb3184c8f4043cb217890f5e824141a860a6290f1c228c4ec634a3069e8335c3d3e0c7f10418950c7d421e3f0fe5820ac15761f2d04568a1043e9a0a4d0b3089a924ec70ca305ae8f18c1412082506128265c133e15f110418f98c164230d50fc74f98e66f20be9193187c542eb62a7d046d4c98e168a16c5136a4f18e19462fa30fc68355c115a290306628253c3dba0a3e97d1c328c5546208312a182c847d421fcb0b15820ac3c560abb057d833ac3e5a08ad12b08300c7e86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x869054282b644ede0aa51a77c5b8c2d9a16929c77c28d414c209a904ac829e43e2a0a8513b7c5ffc3cca17ef0f0988dbe505e242e9eb7c2a347b392d6f8bff83434191a36a705db4a5be19461fff061e8777458a217bb0fdd821ec18f60a2b0f15834ac2e56093b065d823ec19d6091b0683858ec165639011b3e8d6bc2c121f8d042685efc16ea172c9ad7c77c4635e0ca51e338ff3a635f1fff1b178784414ea0d7505ba85dfc19fe089f05df858fc2e1a1fff105787adc10d230af85288e242415f16310f2285e04194609c10b60821a43e4a1f151134894bc3e26302e9297c328c2dc61ee317178590c2d1a1e0c9717cc814485d362f854485e043e2a342f06518324c59021f610b7e4d0be102208029217c30845869382f861085f52505f201704514c0be138216c113e44ff3e10c20ad897e7c2bec54ee1efa93e7c5e043eea09c104864cf3e3cf224cf162887f7417761fbb063d820ac3c56172b0ef587fac2eb60ceb059587c5450162ccf06528de9a599f08691a67c92043c3124cf862287ffc7d1e1eb705908c13c7cae354f0f8a85d6c11b6082b0f1587f2c5a9f0c1b1ed84d53e195a264f0b8c82c64123a348104158596c15f625b69327c7fac10360a1b0415828ac1a561fcb0f2d82dac3d4a08891c484c13e431e0da905de85c643fd6081b060d820ac14561e2b0b0d85c6c3df61ffd067e82a6410220cd890c7c8bdc19593e8f865687ffc521e17c1140587f2c1656082b0b9587fac2cb6175b057d831ec3e2a250f1687827b416fa1ffd06ac8246471020bef1e3b8c9da5a1f0da905de8835a4a1f1ea50f048c22a521f1fff157b89bdc4bee0bef11078803c3e2a175b14b88236a441f0cfd0fb482c643fd6082b0b0d8326c19321f389007ca7dc16320ae90bc087f2c1856082b05158596c2d561ea51afbc7bc42fc125f79e3b8308464ed29f7840d828ac3cb61ea50f0483084611526f786d482ef47dad2af786568f95c45ef26770f8a832944eee0b7d04f682eec18f6082b0b9587fac16563db093bbc32b442ee17190ff5820ac3ed60bbb05438582413da0d490b6185a4a42ef295706ac820ac15f61ffc933bc5d6c11b62a7784158d55a64ef3a171845489de14a636f89e3bc228c2da60dd305298354c3d1616cb05658cf9a7f6f0cad1d5b820ac3fd6165b0bad82bec2e320b190f8a824744b6f1ea50ffe87bc419fa21b78f608fade2f0217e10615828ac2d553ab7865687f2c1556169b0bcd829e45c6e091d0bc08a4dc3ffa37370f8a8c4dc11b537379f1b8206c14360a2b06958796c16d61ea50f7887824111237d6949bc7bec626f1e2b060d8f8de3d820b18971bc7ffc532e17190f8a8206c14360a2b06958796c16d61ea50f04822242f021ec10b6087c146bad37d7865187ffc19fa0b130bf087b042d8216851aebc2ec417de1eb706c28ab44184222ca9f6bc5c643fd6081b060d820ac14561e2b0fe58586c2e361efb0ffe833f415323367066c4835e2c22280b0fe5858ac10561e2b058d82bec12362167066c4b55e145617ea9aabc78ac18363457058c4a55e1ab21ffd1a2b885e27caf20571e2b8a02c2e320b19112b820ac68ad22578ef5821a278af0cad051a8aa5a68af0cad0fe582eec2f021ee904f64815e195a0a350ff58206c1836082b0515878ac17760d7b0f7d8e25a6b2f172504d487c54532f175b046d820ac3c561fcb060d8a02c2e313a978b7287962552f1fcb0595820ac2e56097b057d831ec712f0c7d04f682df43ff920978f458362c14a61e5306d987acc2f4233178f2c8596419720898968bc37042f0135178b5c87ca4143139178fff82dbc108a2816908bc29c42c423a170b7885d4448153a178fa4899c2542f0cad0fe582cac1056172b0403831ec48cd381798d385822502f1fff1e5382dba402f09f305f98294c12a61e8b0b658332c67cf2de7053148f9e2d723de78b94828625bcf099305118588c2e86379094f3c32b4146a0ddb0bed82eec186a0c75046a827b255cf3ea10fa28784452523d2905d5858243c560a5106b5831c241cf1e2b06754fd9e19461665054985824591a1f2c95b3c59d43ea933678fb58d59a46cf1f6b05438aa9c2c11356784308de9a4acf1f1b046d82b6468ce1f1490b3c7ff419fa0a989733c31c43cd60d6b0415878ac2c3608db1e33c2a642c721f149a33c29941531246784f68330c2e4528678f0685d8477912067841582eea7f4f08310bc04be9e3ed637a79458858224f4f1e2b067589e92574f0b1b0b8d820ac14561fcb04b58869a4b4f1e2b1cd3c341c2dc529a784a8831c2634f1ed10bc04869e7d420c709f53c2ae414d20c189b53cbd5410e126a78ba1831b2754f0dd104384aa9e3f9a16929953c32343d6d22a7853285b8a794f1fff139587adc3d923bfb053a835d4197e163f10038f8ac185e292b04f9857cc17e60a530b298254c17a6160b0f4585b2c3f160ccb1a638952c2d5e081119134a89e716216089913c8f1c584e0a1511834b09e638e0aa504518328c19c216090b7585cac2e0e16e30f098298c578f099304c18588a478f3fcb067585bac3c56172b0fdd85c1c670d31c79f638811c16353ec78fff85b641a520a19055c85abc598e082b0fb58ff2a598f175b1e434d31e14e21e090430832942de21fff11838c91c588e0a7d04fe8fd2c18da2d4b04aa85abc19fa08a30651859843c720bb5056c8333416360a63041587b8c62813247863d85cac165630869623c911c408e0afa9223caa1c670e1ffd1fc38811e10562b869fc3c32b43bd60b1b0b6c858743f512b878fe58c21a670f0cad04518328c197a0bbd0bde827b42dc6171d0f09831b414c60ca90fca87e0c10392a878683878ac2c5630869e43c7ffc15b216390f8a89634168a0bee9843c7ffc11521781050c87d84469527078fea85f543f2a0955063648c1e3ffe1fe5048a8e4042ffa1e0704838341c160e082b0515878ac1a56258d058d87e6c3d360d1b05f782b6414f20a99051c87f443e09200785598354c2fe6292a9bfdc7c245d86) (ReplayFast.packedGroup 6 0x6f610f458294c2da60db3069887d943cb163118b56826b41b5a4e11052b82c5c2f2a16753ca05944614e216a10f5085f1c128e0b470bca859d419720b35062c9784614160d530fd9538469bc267e12e08859d412aa4a111902821543da94a118451832743c860bb505318db343c155c11865b87f3c195e0cb90bca90044640a0c210bc882f543c820d9d054e8b0e416a54011845182674193a1e43041c8298c6d9a0c72b3f0db784196e1fcf0bca9bd843d16098b05298594c13e616f30faa8d6c2dbc316752f705378614e20ce5057282d943c8a0a370f2c836cc14a60cd305e9878cc15a20c490b7857b86b9c22e2f171f8e4fc18da1f9506c192b82f5c30b69041c879f411854ae1840e8588c2f161e93052982d2c11855ce18b1b828dc2f2a0cb937b087a2c13160a530b29827cc10160d33063987b54166a0b69055a820e2dec30c6d34a08360c529557618bff87ffc3bfe16d70f878367c173e09df0b3f879fc2dfe08ff2710834fc2ffe5e21349087afc2cea5960bcb0c25242c11596186568328c2ffe0a3505e19d68410561eeb0bad859ec12f65121051e87ef410fa08110b8e85e742cc60c130409826a43e2a1f6f04a4901842c123a590475833ac7d6e0a2b0f1585b043f360d5b0f4d8f27c3cc9406184c485a442f2a17830afa94e84103a0c6d23d0c7a2c17160a5304a987c2c2e164da0a9d0c5e2c18960a5304a98242c15164da18bba85bd2eb430cad0bff87f2c3ed6179b04ad820ec3c760bbb04f685c742f3a1f9d2b9082044e5421f6f06229e484176e0a8d0fba85e042d82160cb950c5ffc146a09a9043e85e041af6177b0b6087d842ec20a2b06958582412d61f5b0af587c947ade1f1505db879144ede0865054289f7c43bd57218bff828d464720bb70f229e4841352087d0bc0835ec2ec20a2b171f8e4fc2c120dab0636878443f2a233ebc90c5ffcc0821f6eb490c25d411c233292890c28d41356097b2d1087842bc4317ff0b86834fa9c430a351c8087e4c3c0e1fbd0415825eab4430b59043e5a886e502082b0fe587dac2c36169b0bcd8256c1bb617db05dd8781c72024941281098082b0432e2f3410c350c1842282f0fea540862cc26fc0b010c5ffc3ffe1f7f1628823fadf830cad0bff9850413521781047087d842ec278c10eff87c3c1b3e0b9f04ef859fc2dfe1eff0f1787afc2c1209ed0f9285c7417ba0d3f0b3a85c342ffe5ec105db87914e9815ec191e48f5bc14a2081104b5835ac14561e2b04f582e6c17f608db04c487c545d42094d2e60c219418864cc18b3c877e2e9832e3f1c9f831b43f2a353ebc60c32b419462c5105ba878f4117a0ae3068785a7c2dbe087f0aff824fc135e16bf0b178200c6472167504fd8c7841b6e0d2b0f22832345c7e393f04dd85cb43e9a179534a09e50612aa167d1b525a5066a7e0c6ca4a0c5ffc14fe2c510f3f58506195a17ff051a9260458a209ed0eff87c3c1b3e0b9f04ef859fc3cfe16ff0fb785c74173a179d0fce829e4186a0d3f062285c346f4e1ef10bff96e04176e60410f5f825d4597d60418451859d45c7e393f063682e0c2c461e9304c98298c527e16caadc0c8f2410223d6f04b5835ac14561e2b05f58236cb3021de50bc0821a466e21f6112b387992b3033b7f0f8a5a6063d9a1f2ca4c0c32b4194617ff045e8338c15c61eff05ba8200c2df615fb051585cac17d61fab0f088d59c10d172818bff87ffc115609ab0f3587bac3bd60b1b0bad82cec1576167b057d87c1c81021eff0fbf8314c16ea2560a040c5ffc3ffe3aff0bf887fc43de273012f00823fcf6032c512d80c31ec2e564b0185958a2c2e6030cad06518a2c41856162b0595825241a920a2b0f1585cac2d0e0d07063d8e40413da1f1505ce85e74114a16930b71578062ffe440106869e0042c4a36ff0f08829d416ea1f6f069f9c8062ffe0c45054682edc2f2a1f910bc187de418420d7319a887f52880370013c00da00412921f14b400ce4049003224906835c006195a0ca3050a877942ec20d4905968284c2f020c2b0b1582cac14561e2b0b9585a1c1a0e0c7b0b71827b4173a179d0b494dbfe146a095905304ebfe2ffe1fff14b7877fc3e1e0d9f05cf8277c2cfe1e7f0b7f823fc593e0d3f0b868adfa4eff0a5106384edfe194a086895bfc32b42ffe0bc3051e85c74173a179d0fce8c9fc188a1f850f2287dbc2fde0bb705288a9fe3fa20bb0993fc5ffc5b7e0bb71624825d4151a0c71043887c2411120a5104348f6742d820ad90b158fadc3c56163914984b6fe2ffe0a350b188d2fc14ea16750f5f823842f020c2b0b15828ac3c561fdb05ed830d4597f0acd063a4d2fe5c7e393f063687e54467e1e1104ba8e97c13521f2519af8f67c747e1f14919fc5ffc10c21e2f1a9fc94e41b06213e9c9fc7a2c527f0a5304f9890ba427f08a312d888cb25c7f0ccb04a982fcc485d3a3f86518784474be36df176f821944fbe09890f7c823e42c260a850b7187e6c1456090693efc24b4145a2ea10f06878ac1a753ddf8615858ac14561e2b0fcd8ba84150a21df847c826227dbf25d112174bb7e51be276e9b6fc328c3ec20a650bc0858ac3c560d07175085b8c13121ef90b094a37e1ab60b5b0515878ac18760d3b13e4858b43eea160c99afc5b042f020c2b0b15828ac3c5616ab0b3582a6c123617e10518832642f4a1f389d2fc21a4194a0ad919cf85b042f020c2b0495828ac1a5616ab0b3587e6c133617e10518829e42c72088499cfcc67c3e2a3d9f9c80878b41a5a09070515824ec3c19319f8b1c82a643c36091b0515878ac3f360d5b0f4d89dbc793f0a7905424b27e195a17ff0b04823ac19d60aeb0b75828ac3c560d2b0b9587e6c1ab6093b0b43858ac3d361fbb068d85c1c13da390105ce85e743f3a0d3f16b78f5bc176e1e45120f85e02783f382f14178d07e1a863204920fc328c2ffe3a590b608238415321ebf0b3a8e3bc3c2226ef1f77877944ede0865054285b8c19f216130496828b43c193eef865187c54114a34ee9377c328c14f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16fd062e89f229353542906515c6a6195a086b0f3587fac2cb6175b057d85c6416321f150ffe85974b9521667245487e141b8278a906d382ec42df20950ae54c328c71020ae905d485e043d4a60a906155e2a62cce393f13538b8ba915317810ef48b55c185560a98b318a642815345293d94820ac3f960bbb16288280c3df647298f158b53af6530ca3051a85cec15760afb04018280c58a21ddd0bdd828ac11f616fd0b3182f345691452986a487b84a2522c5105019c4a666520afaa894c328c17761fbb0415878ac2eb60abb057d8341c3e2a172d04018284c63156a2985ba821e4f85172298b94890bc79320a18a114cfb2415f57c298651828d45d92082b38845d0a663e21f14aa14c2c4c4f9164298bff87ffc3bfe1f0f06cf82e7c13be167f0f3f87bfc11fe7bb10f5f99f2417863ec93fc459f2697926e49332487794178673c8a5e4d1c24ea6173c9865685ffc2cea5cc9191c901c48e120bb704f685c74fb6217ed3ce4ce4fc18d959c98bff87ffcac1217c93444877fc1b3e0b9f04ef859fc3cfe16ff0f7f823fcc7120a7504ba9a8c43d7e57893724999243bca0bc32e64c32b419460a353fc4820ac3f960aab0fb58586c2d36179b04ad82eec3c0e160904f685e7410ba1e19040d8306c14360a2b0f15834ac13d6171b06bd8221c16d62301054c85f84102216c10fac821f4c2920a850432829e45d4216e304c482be42c2561498bff85fbc3f0a276f23785b926720208530f03820acff11664985e1832b42ffe7f89041587f2c3ed60bbb0b04827b42e3a085d0f0c8306c14361e2b06958236c16d61f150f928222471221f6f05db83114c0817f89865687fac2cf61e19042e828f2af130cad2d80827b410ba1e191f6487faa97130ca30b718fb042d25638986568328c2ffe0a35191c82edcf7621ebf2b4487bc4e16209ed05dd87eec10561e2b0bad85cec15760d071c80825241a925b70ab44c32b42ffe47093a98827b42cea171d042e878643fd60c1b0415878ac3ed60bab0b048784410c21e2f1c9f87aa418d96889bd84922269e125088b844d6ec415f5508996289eec48e1140898fff85efc16ea5870b784d9c249e131fff0fbf82dd4eae16709962891c26af626e30bd84c5fc43fe21ef13e8496c04c04153098651828d418260c7cbe84c2dd418a60ca3051a9942412c62514b284c328c146a2c5105dd820ac1292710986a4944262eb6173b055d96dc2fc1309271628831ec80e27bb131b855826ba624771053a994c4d4115a098ba682cb2d4130cad0bff92504c042097505ba877fc3e1e0d9f05cf8277c2cfe16ff0f7f827b42e3a0b9d0bce821743c321feb040d8306c1436082b0515878ac1a561fcb055587dac2c361e07054385c6c11b61ebb05b58e404d9e22301054c836bcc9e21609040885f842d825af13f7885894194a1e2f065c87962fde317ff0fac878bc19721e5905b29d3048de30bb73d78c2a3410e15af186d985ecc14a61e530f458212c18da08552e78c360c10396cf186d0993c446020a9937b8593c6194617ff04a4835243e2a16930b1285b8c114a0a130fb79c80416596f718bff858242f421e2f065287d628ee36b7105e19f5c2b6e322290f8a5adc6c0420c7b2bd88ddc4c6e3172b25809b8c2fae317ff2b389c5c43dfe757186298958415f61efb0415878ac3f960c1b1a675c5c6195a17ff3dd8901c4a56209ed162885c742cfe7db0ab38c32b417761fbb063d95ec410561e2b0b9587fac2cf60afb068382cac3c323901042e828f45902256129589b8c2b0e317ff0f3f9250418a60bbb12fc904c280e30cad2bd8827b410ba1e19158087faaaf630c7b0b9582cac46017bb1a5d896ec610566bb18fe58b20297630cad0ff58786410ba377104f65f6c6195a17ff37189250413da2c51042e877fc3e1e0d9f05cf8277c2dfe1ebf0f0c8c8e42cea1feb060d82edc10561e2b0f2287dac175616090f0882184e9821e2ea958c32b4194617f10ff89c2c413da0bbb0fdd820ac3c56175b055d8341c720209493e985c2c6195a0ca305ce85e7410ba1e190ff58306c10561e2b0f0382a1c11b61ebb1c80825241a921f150b9685a4c78457d3186a49c4c2ba63093f32989d4c29a6316830b115d4c62ffe2c51069f594c617760c7b041585cac3fd60b2b1a675c4c63e2a172d05098c98282630ca30fc6821342e596e3185dd85eec10560a2b0ff585aac3c325a318f6085f82d46317ff05ba834fae4630cad04518328c3ffe0a35069485864d4421f3d065e95d8417fa2c511df8877f4177617bb043d831ec3c22082b0515834ac2e560da105ac8598411561e6b0ef58366c2eb60abb04bd8356c1276163b059585e0410d20a611b3e831f4128209c1047085d842d821f610f928c2bc3be21e090f8485a242cc61ee305f187c543cca1df904d287fe4160a6c912ec8945442c7e0a5f0f0f830fc167e08b70be7820fc115e3be11fa08791419721f4d0686857d4e6a2167d20089ed4414a616cb0be58298c3d260d12bda8c36cc3e961e5904728288ae6a349510529836cc3e961e5904728288c2c460d8306368262c2ca60d33063985d2cf5c149518f4583154dec151518fff99444dca20d0d04568ca9adca359912d28539461a660c7305b4820e2cca309550b3e888943da95a518fff9f144137e1f3f068f832fce7224190be28c228c2cea5f91342892e443c0609030bdb8b8fc3c8a0c22b428c29c41146098d0bc682adc2e6a5b91060557e4614e208a306e287f143d9e0d370b2c82eccb72316530af9890ba9723539120c85ce4687223be0a9c8c7dd4121a43918fa6857d4c6215d918451834f42e7a0a2f0f57832e43fb23111062c566463ffe08df0f2f8ef842cea1f4d3c48506463ffe6e913348832fadd2316750fff96a4416ae66919df087d342bea5090ad48c7ffcf9221e450f5b8ef843e9a15f526f05f246dbc23edf2e705b2463f9208290f3b829dc19722c19062c5e246192a0a950b4a87b546c421eb4a848c29c49c220d11058882f9c162e09170f2285e541972) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e45865685ffc4c621f4f3742829b42c3a0a8d05db8fb7c2f2a4f850fb79b1143f4a41e90bf75b116149240451f648328c3fd61e190bb083384900216e30bc0922a43d865df8a022c22945d925f858f8a820ac2eb54f858bc189b343c9a0c2112308ca643fa95b858bff9ae163c8a4b85854682edae70b53050f6697612c70b0cad050e830742c255d858bff9cc14ed0a0c650b3287e941b5e17ef20c287d3c170a0ab905349fc645c09418585f49ba14107a7a04b742dc8c4c85259c8bb42c32b4194617ff2d8282edcc2f21f4f05248bb2410561feb0bad82aec3e2a0b2d050985d8419c228b10615858ac16560a2b0f1585cac2fd609db049d8341c18f628670b7185e743d8609ed0ef4858743c315b0586e8821c47d921e6ab982c5ffcfa0953058bff987e4ea0a7d059318985e4176e0a112bec5d4163d9a0ca30bff9a0142cc61ee33d02918143c56162b06b58306c754e0bb730bc879143e9e2e713f7485fba8c0b5e7906515e816195a17ff0b2487e942fde1f8520f482edc10e21e6b0415820ec3c761ffb0fba83034141a1e5d06e15a016195a0ca30bff8bb2410561e6b0ff58ea9c176e61790fa782c6414921761067085e042c565df90f15825741a0e48a90f6185b8abbf30c2b0495828ac1a5609db049d858ec4f925fd9056a5a7e64ba22004a4fcc5d8419c25fd90ef4587e62ffe50f905db985e44c621f4f06a482524f5f23ec904035ebe6146a17230f91983e4c9f2082b05dd909e410360c1b0515878ac3e761ebb2d04593e6195a1feb0b8c909e41a3a6679150b8a2c2a1f31ecd2bbc583e6194617e30ff182cb43e2a4f7986dd85cac15b55779a4bc8328c2e461f2326bc85f8c10860b2d0b5d87aec14561e2b0635835ac534d4d798651915e410561e071c05515e6146a173b055d96822d2f30c53203c525e62c0e172b0bb58ea9ac2f30a710b1082914bdb15e79846d87aec3e2a0a130596559e61a5609fab33cc328c17761fbb0415878ac2eb60d070f8a87f8c2dc54279865685c641632095d068e827b2e8f317851d0b551e613560bab0fd5820ac3c56172b05dd8781c180e15fb1334501e614e208a33e5c826341b1a178d04b88239c16ea0879149482adc3c8a242f04f9857cc17e617f305298594c12a60d5305e98582c3d160c0b04e982acc18424ab91df88793c10aa0d35052083104143276b98b7287cc2ad730d550f5a82d041a820c19355cc5b942e614ab98f08859841b421eb512a0834d2f9736e9921ac9af64be720da72c5c890bac9731f1505cd828ac3eb558b98538827cc17e60a5304a982f4c13a60c213d6c57ce6cc7209f305f985fcc14a6095306a987a2c19960ab30f6682a341ba27af10f35835ac10561e2b0f038236c3d760b2d3b1c8599c3f4a7e39045c888c417720a211ef38219afc730ca3268c87c543d863c22bb1cca0bc5bce341eb31cc32b45c0a26310fd387b341ba27af10f3582dac10560d2b0fe5820ec3c760bbb0fbd8286c58a20b190b8c97f6413da091d0bc097da411d20bc122d457f66195a0d5d04ae89f22efb30a53048555f663d9a0a8d06e8821c46ae21f2cb5ecc2dd410f250d9149496b6483b26dd91702577661b061622b6ecc27cc2fe60a5306a987a2c15660a210670858dc93b30ab916a58286415520c6ca0ecc29c42c425ed99217827cc17e60a5304a982f4c13a67ad99d0b85bc2b5b30a71061b890bc13e60bf305298254c17a609d30610933662de21f4906c887cc2c9b317250f8a51366194616e30f6192e244f920b7d056a5436619460a351df88a5e43c22094906a487c54f8b2082b05dd8f5c410360c1b0515878ac3e761ebb111450d6616ca1645062287e143c8a26313a2c87b8ccb320ca3051a82dd471920937061b87e9445923bf114bc85b8c3c221f1505e69f1648cb3082b05dd8f5c410360c1b0515878ac3e761ebb15a45f16611563a711b7f87f74b391745984518328ccb320b751c64824dc186e1e370fd288b2477e21e110bb08368452f21f15045285c942dc60a370f098298c2d960dcb05298254c1b6609b3198b834a44652082b1d3887f74d11165998b3387e9c1b4e09d13d78926663cd60b6b0415834ac3f960bbb050d8d1e2dd330cbd04a4832b4d4527719045c888c4177216453d0c8219cddd23e050b21984642cce6d1906d39ebc43cd6082b0bcd87b6c10761e3b0b4287b344f920d5d04e082b52fe3317f306a98288415660c18bb8cd50643f4e164537749e8647c0a1643308c8599c9a327af1300c8369c2d726d198b109c8a29a331e6b06b5820ac3c560aab0b4d85e6c3c0e0a87046d904643e29611985108d0d282330ca30b428321414f208a50f6085b8c97120cfd0ef05e86611460abd0af18264c2c461f4b06658294c12a61e8b05f9828847a960c6caa0cd2ba42d3255e9300c87e143c8a166706d382744f5e1601984519bba4f5e20da733f48578c13262e3f0b1159fa6114617ff1217827cc2be60bf305298594c12a616cb04a58332c14c609bd05f68f4b2abd31e6b05b5820ac1a560bbb050d8b1442e320b1906d48d15a83d35ae93f74cb8bc10aa6820b774c37441b4e0c310b3396ba4a9d21f952c1056ba611460aa311b752ba610ce1ebd0b5e902a4cad24d6925b497da489d26d692a74c30c481d21666a274d43a4ead178e984f98294c3d1616cb3874cdcac18d950e9bd788369c81d33c1f3fb4c2554f3915f698f35835ac10561e2b05dd87bec58a21ffcbdb4c79544ba217950f6a52da62bfa1ee10bc087f2c10561feb059c82c62dad30dd106d3535a63f0a75698b3387b8448f16569a7d487f7458a215fd05dd85eec3f760c7b0415828ac3c56172b0f35877ac3fd6175b0b438341c16561f152a34831143f0a1e4505338599c1b4e09d105d88e2042df21e18aa34c5e0410621ecd065187b043c320869045285be42dc60bb10b498369c2c862e2ea7d4dc6a410560aab041d878ec3ef60a4906a48778413821ec1058c8306c3c561efb22d487ff29b530cad065182c4c18ba16fca2d4c32b49352) (ReplayFast.packedGroup 6 0xa36a03ac32b42f7a0803050182e74b76a17e10b7e87aac2e560cfaaddac5ce43c721f15056c87d6c1456171aa1dac29c4dd6a69b536dac5bc42e9275b58bc887cc2ab6b16753914596d63f9e5e150b675e6d610060b9d05015a6d617a61fd305298794c2e660d8b24ec5fad62e921f510b985bad62da609d305298254c3d160cb324ec5ead6e7aa5134ad5ac5fcc2e520d53055982862a56b0cad0651828d469217cb58bff9d4d43dce09e7285a87b343f0a16450b3387e9c3f4a423513bc88ce2a16b513506e697cd4f9497f35ad9a8fa9abe6b0c650fd28319c2cce5b351f5387e9caf4a2840ad9ac228c2e660cb305298254c3d1616cb06658b79cda6b0a6306a18c012ea6b09493e1a554d62ffe390106298341c13ce0bb70f15858ac7d415135ba1a9df5418ca0b490fd29d8d4e46a3ea0bb1ac7d9c18ce16670b3a96f543f4e0d210bc09c8d6151a1fcb12fc87cb2846b0d210bc05f0d67d421fcb041583524467174358bff836dc176e0da7065b859d419461ecd3bea831942cca1fa50b1b824dcb7aa6755061b5df563d9a78d4abeac2d142d8a1f45066289132b7ab0ab905349fc64586973d58b1899554e5aa62d504c285854cdaa55d50fb35d7562ca61ed2aaeac33041a920ce1065788ca410560abb2f6a8593c2e8a78e52772879babdab57c50af7825143cde22c5277259b561b9a5ad5057087b9ab5ab0ae137b29799295ab082b0f955cb562ffe0c5326aa58b56daaa1ecd226a821e43f721f67066087c848b4a1f2aa26ac2524f1ab0cc1346a5635614f21f04b46ac328c146a4ca511945435618f63e18b06ac328c146a175b0b9d82bec3e2a174d06098280aceab280b3eaa87f2c2c56082b0f1582aec15f60d07147285cb2faab280b17808b142daab17ff26aad571413cd75558f45831b2aaab0aa50ba6595562cea242f0f2290552b2ab1fcb041582bec4ac2300aa8aac35142e8a17aea0aac29c413e60bf305298254c17a609d3266c59956114616bd0f5e890bcf1d23204a52ace3942e597255865185ffc146a64550f7f8258c3dce0c5305ba821e44a296455a3d2826142c2a091505f296a5414ea669538ca9ee5491ca4e9506a299e5416ea5e150b3359e562ffe5e150bf75ee562ffe6395274a83314176e0b7506d358e562ffe659505ba82edc168a1f450bf7926543edd659586d382d143e8a166705339265614423634b8cac5ffcfd2a09e70f3a87d9afd2b17ff05ba825d43d7d4e958bff87e9c16ea1f4eb34ac5ffc2cfe0b75047356a563d9a0a7104519c394ca2a0d8d05c685e3413461f3f0b3a98254198a1745055b825bca12a68958bca87e442f0616f4a84ad6e44111560958f2797c5486ca0ab6af8ac5ffc2c42242f04f982fcc2fe60a5304a98354c11a6160b0f458352c13a60ab324ec95ae41ac21eb506da825541af96515ab7293054e42a76150ba283514dc2a5e150fb397b943cdd7e159f6482aeabc2b167520f45b8562cce5ee50bd75d8562c9e1fa70b3a85d8483d20b8f04a29bb941b1d7215a47287d9cbdca1e6f04a2857bcaf8a44e4a60ac5ffce3ca0be921b298d94196e0bb70b3a8228c178657e50f1b82514126e2e05141782a8c1a863e04abf2c79e49dca0abb0f5d826ec10561e2b069587b6c10761e3b0f0382a1c14b609fb0f62830c42ec244d9148287b8c4f9216431f025c79695ca0cc50ba28369c3c6e5ee58bb09bb965df24ee58b96829349f8956e5a1729cb9495ca0cc5065b859d4f6d14ae5a1b2830dae5cb0be921b29a7e4196d42e5b4729e3942c9e16212bb2857bc128a22c50f375139619c20caebc72c351484ca15eeb472c59d47dbd48e58b3a985e2e1cb0ae104739799417d263650b109bd96faca73650b3395d9692ca1f43066885cc413ca7865108b52d9677d20bd2b9b2c2514458a0a66b1b2c369c86cb1f4519315f596b2ca166704a28299c2f2a456522d282aea8acb172d05269df12b2cb57c50af08319a92cb0dd31e3b8354c3d260d4305658288abccb17ff04738279c3f4e0cc50ba2835141b4e0a670b3395e942e5a0a4d27e29099614e21f43066883084d0ca74790b9885bc413ca786585e99619677d20a22b432c374c78ee0d53056589642c0cb08550bd082e442d520b3127d2c7904770a1ed2abd2c2aecd54a09baa3d2c5ffccb8a74a504f387d9c18a60dcd0f3a9b694afb21e4506d35b696ed4a08b9131882ee4d34a0866a2d2c20ac437179a58b71823f4971169a5abec8369c2c4261a4a8d2c594c2de561a58bca906962f2217a10b948a7e2dd4b0a21042a82f52ed4b09493e5255a9619aa1780b352c32b418060803060e94c22d54b082b069582eec3c0e09fb1b3c50a967ff20d06be52c328c146a21b92652c20aca21174a5a9e29d71418a60b75043c8a4a43d9a0ae1065b87cfcaa4a164f11648a5e4de4b09490f8a96c94e64a082b055d914942e595b25851a822948cb24a24b992c2eec7ae22c51040d8306c14561e2b0f2d87bec5c5155258b1085e54d2494525865185d6c45fa3260b492c3384195e0ab933e2857bc3f4a17612812878441b4244253e12879bc2f0626cd0b268c47472954a258bad82aec3e2a172d04528c982f84b0a350bc087f2c105608ab0bad9936414c1442585388b6c47b720b550b78836444d715025865185eac78520d2b066d826ece8514fc58bca9df162f0626ccabe2c5884cf8b3ea70b99832cc14a6095305e98274c422d53c58b22879144c6275c505ba8e32415c20cb6bae2c5ffcab8b0ae10f5f597162ffe0cb50b3a9a5e42cfe09e72fa282c5472021e0704838341c10560a2b0f15879ac3fd617eb049d858ac147644c5065685ffcfe8a0bb730bc87d3cdd0a1ecd0b0e878646ce240c4a262c5ffcfe8a0bb730bc87d3c5ce20b190f66903167f4e49f8bfa2c2a34754d5f458bff9ce14a28a6b850bff82a34176e61791f6f898c43e9e179527c287dbc83d217ef1764820ac3fd675458b8c82c6417523880a2a2c781c1a0e082b0f1587fac2c562e70a8a2c5ffc3d9a5b853722985e49709))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165304a985b4c1b660ad304d98cc5c2da21f650b985a1763f960aab0b4d85e6c150a0a790bc08250417c2280b1df88b9c43c22081b0b30836843e120a2b05cd85fe41a526c912ec891c74d33a0bc7045b85f3c3c3e0857061f93784fa39699db28898a7419ca0b65354e9e2743cb20db30bd98294c3ca61e8b0425831b43f2a5a9d866e973c2d53b08a305d185e8c13ae4de0b14ed72742f6e7d1d049757276f13a7d1d0b1b9807419720cdd330e93942f13b1ecf041782b3ca1220cdd06368262c1b1616530f29834cc18e61eb305b487c641871471d864a82a542d2a0a5f0f2f85ed42cea160b1d9082cd2fa3b08a3388e8780c1a060b3f05d785e5419724e510b298222c2f2216f4b88ec29c48c3a17710fb88215c162e0cb927289424419ba661d8b298d8c28c3b541d061f822bc19724e510b298342c1116098b0bba831b418aa179106c185bd2a83b601d066e831b43d160a5305a98308410aa501d8bc887902c03b6fed33f08347c2cea5f90b7f6c7cfc2cea6850bbf6dcfb419ba0c6d0f458825c14a61f650b699d6d2e7db393f37b054fb6f36a0cacb1f6c3184131143ed856685df453cd5ded8656821742cba0c02baf6c328c3e5a08ad0b668ea82f3db0cad0ef58366c13f21df9068e85ea2c3db08cd0531507b62e520a190b998294c17a676ed9d0b95bb6db6a0a70b376c274c12a60cb31ef356bb614e2692d065a9ddb43e020881068882c442ee21f710fab8275c166216d304e98374c14a6095306a987a2c19660bf30565830646a2e0c6d04ce9a532eedb0a7124d683254152a169504368207c1abe0adf0eef82404135a0bd504f9857cc3be60bf30bf98294c2ca61e5304a98354c17a609330b59821cc1a9616cb05d98302c19e609d3066582acc18320a192236826641b321e99044c87cd413b24c6d0b7887d24ef994c6d845185d242bca09e31302511b614e217ff2bd6956b43f420b990b7885d24975a173104be85e242ea21f893ad655eb614e208a30f5e85e6414c64cd925d6c29c41146174905d285cc42bca17510bc48244ceb5b1fd90bb4556b614b21f350fb2823943e6208f50b11526b614e2752d385685f24105208f70ffb878041b5a0a190b9987ccc19660ab305298594c12a60d5305e982bcc176609d30bf99a2b42de27eb50faa85f5417aa16350f1a83162d15b1fa1069287e62e15b0a7104519f4b42f421729050c87ccc2ca60bb3062c87e64127a0dc5392656cb611460c630fdf9c932e65b09d304a982fcccd19432d84f999a32fa5b0a71045187f142e7a724cba96c228c3c0609030b948286445a20cb2b496c228cbc5a1e030481826fc2cea7e2d971f8308abc5b43cd39169a8b415660d530bf9968b42cea4bccad16c2fdce7996a2d860c87f24d799722d853883254152a1695040f8357c3cbe0bd50b3a827cc2be60bf305298594c12a60bd30b058302c13a657cd0b7887e843e920d353be6c2c243e6157cd853885d242e621789042487ad2d79b7a7539e652f362f2a1fd4b9e6c347c157e1f3f23fa50f3614e21f0104408344416221f57052b82cc42cea16d304e98294c12a61e8b065982fcc183235170bea8367418d94ecd853885ffce49a0ca10b50833c43d0e08470f6385c9c2c024a4d0b1094534d9995ccd8f2a85f52d99b794d33a687a2c13160d8b05298594c3ca6173304f987d2c2de609cb060c9de34133a6f4d8bca82f5456ce1fd4aba6c28142da1674d863693534ba9a09f30bf98294c1aa616cb05599de34133a0c18aea6da5343d3a668ca6a6c332c12a60cb305f994e341831794d92e897934ed19694dbbc685b2c14a65b8ca8a6c5af43e5235171e0c83162bc9b1e8b06c58294c3ca60db30fa58272c67220b250f5e82962949b638d05c35c936811a418d24468200410aa0a210b9482f541432173306598294c12a60af30b658332c834a7f8d2fc682a34156d7f8db3c697e368d1a6f8d8faa93e363d3a778d84518dde41445678d8bff8303c2ebe5d0cadc6c5ccc6a2e0c19063694e361b3a668cb1c6c2a3443c5438dadd882aeafb1b0a8d0bf357636128a0aeeb6c6c285c2dee0a0f0bd382b343e5a0abb041587dac931b0ae10b045c6362ffe1e7f10f18339a831b17f306a982accc1196e8d8ba487d242de1768d863682d54cd1b179505ea51a36144217a10b9482f5414320b550b9987ccc18da0a530b2985af43fe61753060587e2c103a08350f20823d43e69488d8f458294c2e66608d85108f79a811b0a213d3a5fc36afb27b0d041587dac2c1236511d108994411597b0d851a822ac13561e6b055d8784443e20a60a186cf3c448720870ae86c59fc11ce34a3055b5d436bbb20c6caa86c5ffc3ffe0c2f04339fdd43c5d690d853885ffc3ffe41f523fa82f3c2cee0d4706178219c3c5e0d2f0fe78372410f20c530b3a8b81413e60bf30bf98294c12a60d5305e9824cc2c161e8b04e982acc93b27f75108b923942e9217310f9882d44109217890b20820642ed20d9d0b4e82ed28feb17ff0fff85ae4f4ea0cbf0fb387afc1b92087906299cbd2bbeb1f6b067585bac10561e2b0b9582bec100e1fbb0b83899a293eb099d06365c7d62f4217291d928286283eb1fff3b7a85ae4f4ea7195065f5dbd62ffe1fff06178219c16ea1e2ead7ac36243de27ab53a525cbd6134217ff0fff97dd4179e167706178219c3c5e0d2f0fe7859d4feea48e51217923d62e920bf3287ac254c13a675b4a07ac778c2c457f75bc3a828dabeeb16b92bba99dd4f4ea095eabbade9d42fed6775bdba9e9d43ecd7b758bff87ffcf8ea7a7506df832fc3d7e5075233a98694196d6d75a0ba85f84eaeb0d890f789c952caeb08550bd085ca414321f330b2985d4c3c821e9121da505d6155616ab0415828ac13560abb04758cd02cceb7eb53d6c519d6151a3fc2bd3ac59d4b56a2c34b53ac33047d423eb70fe582524bf0942758bad87c52f8eb17ff0fff85d5c3dae17d70b2b956d42fce787585468d28ab0eb08bf058f8582290eb0cad051a89782a0eb5b3511f3581d6cb6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96ead71c5ffc3ffe5da32c718349c2dfe09ff0bbf85b9c145e0c5305ba821e42f42446337ee82d3ab1c717ff37b1877fc2bce09bf0497821e42cea4d6329a15bd8e2ffe1fff32b1829d42cea1fc706df832fc3f9e1f670f5f821e418a64d630bd09118c9fba4d3ca6b1c7b749a7a17a136515958e14e27a630f6e8f2444c624d3d0f458362cfd460a530f2991e8c2da61fd305d085e8418821ecf3fee5e98e2ffe1fff3c318331c113e0d9f0fcf8799c3d9e0b750629821e42f42446327ee85e3a88c70be93f515e18e14e27ba305f4898c4fd4647a31217827cc17e60a5304a982f4c13a63a1706209ff728f4717a104175ee8e14e208a3269e9a4341b1a178d05b88268cbe2a1f3eaed1c29c41a220b110fab8275c14ae0b310b3a85b4c13a60a5304a987a2c17e63c9113835fa8ed946092f0f67828bc105e1fcf0b3a82154e5466b03066e85d74847972a38538859048446242f066e85d74f0796ca384519cc0c127a0cbd0f5e85af48d860d290bff87ffca6460aa705eb85a3c2fbe1dff067f8579c137e0c5305ba859d4a6860b5d3ea185d142d5208eea991c5ffc3ffe53c323118331c3d2e0af7060f8227c2d3e0d9f0fcf8799c16ea0c530b5487ebc2e8a7d433eaa9bc2477e21e110f78825242ec27c24a311c21542d527bc32111890bc2eba48230473950f284470a710451857cc17e6165304a98302c13a63a17239e826342f1a0d34a411c5ffc3ffe0b5d0bae950f4184e0957060785d7c177e167f334a8314cfa857bc38ba29455412de41e90bae950f2a78717ff0fff829d42cea1fc706df832fc163e08bf0b2b85afc1a3e1f3f0fb385fdc12be1ebf06299bb0c2e8a16a90f375bb0efa860b5d0fee9f554b5ea5088a361c5ffc3ffe56833ca1829d42cea16350fe3836fc197e0b1f045f8595c2d7e09bf0f9f87d9c2fee095f0f5f8314c9e867d4305ae87f74faaa5af537a1dc8c4a1114f4386a285d142bde1e6f261e98194172217510f209790c6d01534384518780c12067e2cbea1c280c15f61efb0415878ac3f960c1b14058f6c2f287085537215650e15f61efb24a1c20ac3c561fcb05dd8306c50163d70af21c8a6416a56e4385388228cb886658304c685e341a6a080b06058294c2ca61e8b0af9831b42eba242eae21c228c2ffe1fff0b018780c12060b03055382f5c2d1e17df0aff877fc19fe15e73f168314c16ea0b5d050182bec3df6082b0f1587f2c17760c1b14058f5c42e8a08ef0f1282e441af21e410bb98254c3ea5658384519b0f414a61e8b0b65831b414c6175d0f218b8ba830717ff04c382dd43e4d6e838656828a42c520918ab41c5ffc3ffe0cc70f4b82bdc183e089f0b4f8367c2f3e1f9f0f338347c16ea0c530b3a82154d6060b5d0bae8280c18da0afb0f7d87a2c10561e2b052987f2c17760c1b05a98a02c3c823d7105c885d143f5d6b038fea9c7f42be5730385388228c89fa710306e287f14153e179f068f859642cea0db32fc88294c19ba175d3aaa5c40e11464afd350185cf43f467a0306d982ecc14a6165305e987b4cadd97a038b2c85d9418b16a0385388228c10aa6dfd2a01826342f1a097f37f687cd419ba47bcaa01df0f497fa09bf0b3a99ff4eb6a16d30f698374c14a6165306a985acc17660acb198b82394f5f967fd8ba4827942dca7afd17a89a37297fb2c9124a88294c2da60db33ada87d94752d6dfd853885d74dfda6efd052982f4c2de217493ada87b4ce3fb16530ba994072c3fb0ceb1af89fbf63c56162b14055bbf613e61f4b05ea87a74f6a21ee505115ebf611461e0304818208a95fb08a306929d3f43cb21659065c85cf411324b7d0b595d3f6176616530f698e85a89fb0a7104519c5f43ce2097139be9ddf4167a0abf0b3a82154742e487d059a5ddf61146543d0f018340c10aa164122de8e85a96fb0a5324be5cdf62d5a1ead0bae925f414a616cb042a8e85c13a60dd304a98354c17e60acb27c682f5292fb16d31d0b5c5f6837a0a710451969f41b8a1fc50b2087aa474821e8b052985b4c1b66673cad3ec228ce0fa0b3d0fd182afc2cea4c7d05298202c2f2a0b34a63ec29c417a616f1042a859042e920b350f98921f6ebaa0c0ab83ec29c411465bbd04c685e3412fe1f3f37f6859d419ba173523dec31b45532080aaddec29c41146543d0f018240c1a0669bd052982f4c2de208550b2085d243e6245bd8f698594c111616f4b4dec5b4c3e96082304f2986f62c821f30a0dec5ab43d5a44bd068f87cfc8e7a175d042a8590417aa1e9d3a5e8294c17a616cb1b409de342e920acb0f988354c1ba574bd8b6987d2c5cf21f30a25ec29c4114616753d9e837143f8a175d1217857cc17e616410b298254c176609d3339eddae414b1473db99e829c2f67b0a710bae9bfb4485e733d84f982fcc2c820a5304a982f4c13a67fdca69ec228c2c9e1e4f04c785e3c2c2e0b4f0467859d42f420855391e85d7412aa2e3f1217999544ea209f3052985b2cef1a1e4305318278c81e9723daa1e9dfb42d7a423d86369f0f63d160a53361ec2d4ca0394c3d8f4893e94742d543d8538859043d52783d863687a2c1b160a530f2985b4c3fa63a173feec7cc42e9216f0b7eec7b749fbb16b92d765df7617d21ddd0601829f4d0ba082b0f75877ac3fd60b19048c85f041a520869236e99774f3ba09411f5b59776178e0a5f3bae5e77614e251dd0b3093b7419426510a8eec3254152a16950f2f859d47a4209d4a76ed6b743c8a09b7326e8369a8dbb0ba704908fadab5bb42dd06d08f77c501608673e6e8369a85bb5d91314e5f3763cce08e70b738579c3ece16752c6e59376d33a280b06d08f77ab1bb17953bf65a37614e208a30be982ecc18160c59042a87f14116a098d0b785dd76116e17cf0bb3857dc3c7e1e1f042b820fc115e280b0f22832e47bbe0da1352e87984ecba218105e985f4c10660a530b298254c2da60db30639826cc662e08390fb285d042e61765d9a0585d2416a216d306248294c3c656a5dbe8e8258443020bd30be9820cc14a6) (ReplayFast.packedGroup 6 0x172ca365c20ac3f96280aad65d7d2c2eaa1f413349831b43f2a68cb0b698374c14a60d530b6582b2c83a65dd8a265c5ffc132e594b05cf5a32e2e62411305e98294c1b065e0aa065c234492ca1730afa5dccb4ce96411305e98294c8659674b9a0594d2a8e971f41046085cc42dca4113101283062a6970a710f9885cc43e82179505ea827cc14a60bd30b78824241a127052aca5c228ce8961e03048182e8c3d5a53e3372582d74a5256e4b861187d2c19960acb05298254c1aa60bd3057982fcc1ba6173123459312ca6861675042a953ca98971f4133465d12e1946450b041282894158e1f1f0af885fc412ce367d0bad87d6c19b6082b0515834ac3f961f6b05dd85c6c13f65d8b0fc787b74fb1623552a399102cb0e97d8ba7ee8273abb17280b14bc5b62eb286458aa6c5d276410320a193cc585da28b177e3332855e62e19a26ab8acc5c21545b620b553d458294c17a61e8b0b65831b483a6468b06e98354c1596648aa345d99d414e17a8b853885b4c3e963a173f5a85bc43fa60c330f298354c1b160bcb06369074cc9174d3119c85122e2da609d3375a8294c12a60933065985da41031408b8b6985ccc13e61f4b05ea92764e61617d306198594c1aa616f305e59be32e6174113108b87cc42c82081906ce87d542ed21ef306a982ccaca176d1334e95142e2bea09a134855642e159a172cb485d7eccb0e6610ab885c23742dba0c6cb085c2004f415410b855d9250c3d755e0b8b69827cc3e960bd50b1187d048c1709e50b985e82e881617953cf95a82ecae6164d21058294c2f2252f2a105c228c17a6090b0b659044c2eea0a630bc895bca8817167512179602e13e60bf305298254c17a609d33b765002e83a6340b0b118374c1aa60acabbf9c29c42cea2e3f12179785491ca393f04f985fcc2ce20a5306a991cf4126616cb055982064ef1a49d904ce85da2f3e708a325b9995cc2c9a179129798294c17a6090b0b659044c2eea0a632b79c7cc4fc260dd306c18354c18da0acb0f219de32a5e716d304f987d2ce97a1f3105ea827943d3a750caa79c7d5417a964f386568328c157616bb0415828ac2c360bbb0f0385c6ca8e60c1d040182bf411fa0a990b7182a9446a97b7393668360c3d066672a5b9c7a2c13160d8b05298594c3ca609f30fa585bcc13966f8d05ea595ce82e60a533cb9c2f4c121641130bba85e443e624713057a505ce13e60bd513668360c18da1e9d0bc89d2f2cce708a33e39831b42eaa0bd504f98c81414a61e430b658298af8e71e8b33498294c3e8209f305ea551ce195a43ed04f6511ce17761e071f0c561ce792268738f458362c14a61e530b6987f4cedd97fb38f6e87e9abf670a710451828d4131a178d05b887a8c11ce4633065a82b34bc6661330f279aaccf56661b3057d827ec10560d2b0fe587dac1bb617db0f03826ec186a56a51bc0586ce195a0ca305018300c2f7a0bbd047e85df42dc642a504f65eacee112080125595aace9fba082ea559c5a64966616e105579bad415725f33053e9fccc14a608d3066985acc10e60b610f8c85f643fb20a6904b285b442e617f338b9992762be670cad0401830742f7a29e7041587cac1576172d1e058c982966717ff0f458262c727e0a530b2985ccc13e6080b0f2585bccdd4a1f550b6a82ab41b3a09bd040c829043e696133aca1958ccfc6737711628578ce16ba1edd0f279650cac677d4323e98300a8c671f3f0b3a9bd8c2d320855321982d743dba3c910f2787a2cfa860a53065e8202c126964338bff8b8fc485e15f305f98594c12a60c0b04a58274c1a6a09350620826f43e620bed04f28588a8fa70ca334e982b34af4a08fd140585cb42c56081312d35f74e3dc61ff93bee5b74e19824dd38bc085c8495aa1fcab2e9c25241a921f1527bc87cb2d3a737712ef15274e109e43130b9b5474e2c8e431305c35074e6ef208a2bf69c793c86260ab6b769c228c2f5a0da3294955b4e10821f810bc19eb4e3ef2097305b987dcc14a61e5306a982f4c121616330b459934c2dea1f510bba5934e14e216f10bd09e14ab1a7689512529114a91a717ff29a985e0ceaa60a5305e9829cc82260d310f698594c1ae644530fbc831e43bda4153044e82772a6a70a4b0b258294c12a60bd304e99044c1a6175538bff85b4c12e60a4b0fa5834c43ef209e50ef68208c3e3a09dca0a9c5ffc2da61ed304e98374c14a6165304a98354c11e60d730b2582b2c2f061f790ef6827743e3a090506b28208a98a716d306d9834c42dca1f98a229c5e0c16f178538f2685c22b0a70afb10d09814a90a71fa13829c7d241b227b92b029d08a46bc1405386568328c13561fab041585cac9b2557938b0488b241a926f24bdc9c79343e6217090f698594c146553938539859cc14a61e530b6987f4cc3254d9385dd8781c2bf62ff8b2c9df50c77e235f114bc878442eb208613cb087c52c32741130f985064e19722761188882962dd273b010bd287c52ed270893117055a4e2e8a2e20b349c7a2c1b160a530f2985b4c3fa641130b9854a4e114617ff0fff87eb42c061e03048182c0c174617a3045382a9c17ae168f042f85f7c16fe15ff0eff833fc2bce0c5306e4821e416ea4b13059f51c4e3da61653044556c4e3e5a3a21045652c4efa2617b7218987b74119d431385908c8e2fa2716310f229f04ada27280b0b1582cac3c56172b2289c341ca1a9791385389044c3e62173104c885d442de16113914c9044edd1a0a70bf09c5e442dea088b0b2987b4c742e0a710bc887cc42dea1749113b87c2ae4270ac52ca1965545016218abe09c7b74119e7de3047785d14b2867d43060183084bfc6280b0bc08d7c477e21e11047095b8cb1c55fe38b1582cac3c56172b0683831ec7c325ae306518d65c2f7a0c930b7154f8e14e217490fa49bb8afbc70c213af15778eb2860c03047e8afa2ebc70b9130f187b4c1ba6165306a9835cc15960b7904728208ac3c70a710f988e85c2e926ee384f285bc496ca7afcab71c2184f2c23596a371c5d14d12a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd304e991a2ac5f76f7b2e7d9f3eedba6499aae7dd4bac3d9d6cfb8f0f8215c187e1e3f223d593ee1a6e6d7b0f6785ae4c4b60d1f0f0f82a3478c620833d3a85f044a856f7b85388228c88f6098d06c685e3416e21ea304d1955ec156e21e30686830fc3dba757b36bdd266cc4f63ea0babdda1ec105d557bb8bd83234187d457b855d826ec10560d2b04fd9f36ae2f717ff3e3d85a64933617c1061f97aec3e7e16752f8a9c42c2dba1e8b05298202c3c9609bd042a824d2c4f71fcb3be5941eaf8f7082f0b5c830fc3dba5b2cba3ddccacbdd5547b8f9687b34b795447bb1c6921eaf0f71edd2a869a1ee2d72724ca43dd8eeccf75707b8f6e93b32a0f7162b0595878ac2e560d07063d9596a9f770a370b5c9ceec116d67bbb6e99266c146e08b70b5c85c34e7771edd392654eeeefd60ca2b1dddb74cdd7543bb8651828d43de25d9ab6ddc7a2c1b160a530f2985b4c3fa641130498566ee19460a35045687cb41026174d1f60820ac2e755ebbae7592baadd77499b312d82084111a42db27b585f3af57717ff0fff85dfc3efe08ff067f8289c2c4e0b570bab8583c113e08df05df82b9cf2761e150f648232415921eb70b0487dac19d616eb38ad820ac3c56172b061787fac15f6162b0fdd85c1c3c8a0a0306018f864731616af065c914ec1a9e163f2a9dc7b74191a525aa29dca02ce3d5793b8fff9036c3de21e09371d904ec3c8a1eb6a09dc7ffc8626164506a75b8ee3ffe6ddb0f5b90c4c1a9e43db24cd858fc3ffe583b057d857ec7fe231e1041585cac3e8a1fcb0fd582dbc75e21edd274d89bcab0770c03312d82884a075703b91f982dbaa0775bdb0fa29bf6c1a1a1edd397a5bf6e1946277f1234879ac1126082b045d820b2b7b71fff05b798f6c1a1a1edd11f958f6e3dba2816a1edc7884d9b63ea0aeedce62c2fc16ddb8fff858c4c1b62d99356d8353c191a7adb140587f2c2c560b2b2e75820ac3c56172b065f82bec1a0e0c7b0b3a9596ccac57adba4cd9896cdec56adb85f49b74c9336625b064690b6e3dba690cbe6dc2eec3c0e565ab66dc7f2c2c560b2b2e75820ac3c56172b057d8341c18f60c031cc58fadac1b70c2116cc5036e3ffe595b06a790c4c3d6e1e4516cc832341842735b2b8d9266c15c258e2b9adc24845016779b0fe5858ac1656082b0f1585cac15f60d07063d9596cb1c5595b85f49196c19826d9ab8adc7dac19d616eb0415878ac2e560afb0fdd85c1cacb70a0334f58300a8cb7489b38948280c80b66c5aa52dc2fe4fb3617f8a92dc5884bc59625bae758b20284b717071f0c5f16e17ca08152bea5b16eef363211067083524149217810615824ac14560d2b049d823ec2c7645a8a02dc32b414ba569b25cd91e6cef375ceb0bc055e6e14921f75050651e6e15aa1edb041587cac2e414b9b9f50830acb9d60a2b04ed82b52fb3709450b3c5766e1a924a54b6cddb46cae354d9b86568328ca56a0be30f0e82dec18861e2b0bfd5266e80a61e112c298218414060c032b4d85d84ae354e9b8fff8c9643d6d569b851a85e043f960c2b0b1582cacb9d6082b0515878ac2e5608ab04d585aac1a0e0c7b0f089a7ac731635f705305626e3d8a0a790f425226ee2520c02b84dc7894bbd648d30ba89ffac8c360a530602825cc88a5571b851a858243ed60ceb0b75820ac3c56172b0455826ac15f61fbb0b839786ada371ef10bb0828d42f021fcb0b1582cac10561e2b0b95822ac13560afb0683831ecbc371e1105018300cd3d60a60ab0dd36a41419661bb8f58280a8c370a71320d85bc4b8360c3305298354c3e960bcb20e98208ab8370a7105e985bc418aa1e4d04fa5906e14e21f0b06458294c3ca60bd30b1985bc482260ba13c295ffae17a64113062a85aa4f5a577eb845687cb410267692a3f5c29c419420aa10b508251c2e8e1f4705a3878941b4a4192aef5d25948bd61f31069887e0410827ad2a2f5c279482264b650b115a7ae195a27f906515c7ae195a0b190b8c977b4123a09ecaf75cf6e48d1616d306e98294c1aa616cb05658c6e2b5d717673fd995f2a95d7576b3c758b202a5d76fdd0bc758bae2bee087737ee829dab9d71fcb0b1582cac10561e2b0b9582bec8a2578eb84888305c3d2e179704ab8335c17ae09f1068b9adac3c2e4f6b8b5c99cace455576bb0d9999ac13f60d2b04dd9642ad6d757a52c858293419460a352a9582bec2df6082b051582eec2db61f3b053d85d34102617e3062b829542f2a15f52a3982c74175258733be28225aecd7662b1e489662accd761b3057d85bec13f6082b0515834ac3f961f6b0b0d8256c1776171b05cd87cec19b609a12cd58b204182e1e970488822441522095705eb827c417e24bab040a828d42e9a17bd2a3985b841b520a99046c52eae2dc20ca3051a85d34e25616630bde8c5f43e2a08970fc885e0ca72660ab3c55566aea3562c81051a827c42e9951ab86518598c3dc60aa504a685ef4ea560911044882a44182e1e970bcb8255c19ae0bd705f88785cee561f1518be8225c3f22178329c9982ac2dc278ab854c8799411b21ff90694831e42ef160ab84b9835cc14a6165305e987b4cc325772b8b7091cacce576873399551cae15321717046c82ae41a52632ab995c7d7415ba0c6cb195dfcd414320c97188e825142f060896ba95d08a42c11552b8651828d488e60a0304158204c2e76174cb895c328c146a1de50509983542e9a082b0f9d911cc145616fab315c7a2c1b160a530f2985b4c3fa6468ab915d9bb483d9522baca58308c3e960acb05298354c17a60dd33ef1823bc2e8a094504678845c3fdd482ba9f682bf413da0a9911aa500ae3c2208e104308c842df970b730f2985ecaef97082b057d55f2e2bea179523e5da72cf3e57bcb95e39b4d2b7971f6b0f039d7b42c1173cb8b5c93b32a79717ff0fff823fc10f20ae6aee5c5ffc173e087904b35d72e2ffe088f043c85e9a8b9717ff04c3821e43e4d69cb853885e54f6e61e4d0b26999cc1b065e0b052982f4c2d96400b0b7859b2e871a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6574a5ebc5ffcbaae0c810be487f2410521fe7047b87fdc121e0d0f0f878323c151e1e0106d691d9c16ba08190b99832cc15660a5304a98354c11a60bd3043982bcc1a9616cb04e98332c2fe641130646829c4194617ff0f9885cc4de9a4b973f5a8334417ee16f105b085ddc3c12099106bb9de34c5d6339112c885c94128a16430f71825f4c6ae1f150bad820ac3c0e0a873cd258d5e134a17a5061c879dabaaf7ae705008228cbcae16030f018240c16060da305d185e8c13ae15ff23b382d74191a522aaf2bc228cd72e1e3d049e82cf43f4608630fab827fc2d5a476705ae857d4191a68572c0599a346896474b055f8274c12a616e106598bcac3d5d6857b82b9602ccd197057a7cb9015c2cea49faa02bc7d542de616530be99dbb29f2f16d304e98294c12a60af305f98ad9c485d6b9786009ce5a972f16752e665ce5e3dba0a71045197f9c178a17c50fe2879c41ae20c8d268b8200410aa6996accbc5ae483196997af8b8294c17a60933047987a2c912e4497375282fcc2fe6095306a98274c19960ab324ec9b25c3e621641050c9362c3dca0b4305115b25e13ca16e505118306416861768a24bc2d5442820aa922459425a912f0cd10fa185812a12f4d8b06598254c19964316af8bc5b4c2e6609f30fa582f54962e0a190b209d2f43bea0b30a58bc5b943dca17310efa8288a862f0d8306118588c3bea460aa68bc5e5410021791210b8347cbc2e0a5304698334c10e60b610b709e85cdd6a0b2eaf0bc27cce97a52f305ea87a74131651a50faa5e85e3e620b310b7285b442dc20b2f053483762842f167512178b8fc13e60bf30bf98294c12a60d5306698274c15661f310598827942dca0a232ba683062bfcf0a7104519579c131a0d8d0bc6821fc1afe0b710f518268c8ece0c8d35599779c2bea6de6aef3c59d4be296de78f9f82b34f56575e786528ff3aabcf08013cf35979e2cea0c8d33835e79e191a77f32be55a79e1b9a3154a4f3c7b343e5a0abb0415878ecfdcf0a49050657b9e10561e2b055d833ac1a0e1f2d3af68db52f5cf17ff0eff85b5c1b3e09df0b3f85bfc91ce0d0d0f6e96b2c10aa766b3bf992dcccae6408b0b268294c841548e7864687b74100217ff14aa9dfcc3d7d5f67964087afadecf1733308994d1aeecf097904988201418f14767b8b399e9c3f0e0c470ff38305c174e0dc90afb85914eace0d0d06469e59aeacf456719cc9a59c3fad4567acb39e59ec20e1fd6acb3c58c4d2cf16213e7d98baae2cf0c95054a85a542d8e09c706cb8207c1abe0d6706e48297c2c8a1edd393395e9c191a4266b933c343484ce0a8d0b9b5099e14e216212f5d82f543cbe09f30af982fcc2cea0a530b298254c17a6160b06058274c822657cd0f9885bc412120b09069a55e9e43c61736b3d3c29c4c14e08a1065087a8411e20cf10f438361c3c4e08a706e482f1ce34e164524d383234934e16310f6e9f3ecd14d49a790f182e1ae34f0d0d0b229229c170e16210bff87b74d14e1699313d8b2042f8e16750bca9aa9e3faa09f30af982fcc14a6165304a985b2c1816094b06659074c166a25390b1182fb4137968a7b9e58251a914f6d7b04a385ae4e0f560a784519249c3c06090305818368c174617a305538275c17ae15e706e482cfcea4e0d0d376985914da4e0a8d0bdb5b49e2c62162129155d49ed24e1631052285884191a6ed329155a49ec20e17b6a493d331c3d4e09a70f338239c2dce09870b229d71c10ce715b313d915ec944e0cc90b6485822944f6827068685d9c2f2a54270b109909cff665aeb34e59dfcaa84f0a8d06d35909ecc567afb3885884a4af9568279651822b4149a77c706d393b1c2ece16212d75859d4ce0d77c78b189bb1c2ece7fb336e39f71c2f8243c7064487ec415821780a1e3df2d42c117dc7baba887c42c116dc78fa28d9b414cd75c78b4c85ae4a38d65c7a08987f4c3ca60d8b04109ccac848d71c7841092c1aa38f5ec7376385d9cff6676c6af63c28842ecd6ec78b8685d9a9d8f0c8d0bb35db1e2ece4ecd23fa833242d9216090fb5833ac2dd6082b0f1585cac15f61fbb212d5b31e3e8a0c70a663c372413426d0704888224415221e9704ab8335ce60e0a4504109811c112e4b4737a3dccac3d160d8b05298794c2da61fd32da3d044c111a4d46a5a3c2234848e5546a9a3c5ccc19660a5304a982f4c13a64d478f9883644add9554784009b91cb28e50f506595651e143208190f729d6d41ba6496506a99122c159637cab723c34a42e521641068b87cc42e4a4965375a8325c2e2e09450bd2992e413f1424784f285b94822645eb05e987f4c14a61e530b9987d2c1b160a19060c8288c3fda49f4b023d4a1ce30e1f910446982aca7260c792dc387cc43eca08a904bc56e1e114616d306e98294c1aa61e8b0b6582b2c83a62bc73bc68588c14c61e431ba85161e7c560b290f1285ccc53961f32b8c3dccac3d160d8b05c58294c3ca609530b69825cc3fa61e732089831e417221f310be1822a42ef15287bf839ccac3d160d8b05298794c2da609730fe99e44c2f86688705c89b6ead10f0a710ba8878c42de20925045487de2fe0f1f912b83822343e62178322f555c1e111a4964b383c5e54b60e6873388556c1ec2f248f50fea52c1ecc56747ab983c5f9cfb1a6307a6038f3f2860f0ca304568f2843e596d07ba03834348a0e0a4506469b3ea8a0f0a71388385dc417ce49078b228878ae20f61070b229c01ac20f0a7136bd9896c410616451e318878c4a861e7106b887b3c3f5e17c11f508f8ac3f96173304158294c15760bd316705301e108a21e2ba03c228cdff660070b229c01c900e086331c65201ec9f66f7ab803c34dc136e67bab003c29c42ee20be70b2298e32dff70a710b1882914d9f616212f5d997ec1a220b110fab8295c166216750b698274c14a609530f4582fcce2162706b2fdd8becdba6499b051785ae4aa7549fb8bca87f5413e615f305f98294c2ca6095305e98302c13a656ed0f26824d2f5f709f305f98294c12a6) (ReplayFast.packedGroup 6 0x1e27049385c9c114e0ca70b00821e418a60b7533d382d74a43e162105e35487ee7de0d0d2e0f9f07ed14e0bc6ae0fc5a642ffe15f505e385e549bde17ff065a82b34e1124b730b70993cc168e172d052689b343d060d8306368b52c3e66165306058252c137a1f34a5f7c59942dc573ef85e383234d14e16990bff85e54abde4def8be3859d4d54d55ef85669c224c9e61f2cbcf7c7ffcc5de177f067f82d5c2c1e089f046f82efcf5dd5eef86ba858fc197e76ef8b109979aaddf0ad90f1c87ff28ddf099b0b3c5ebbe3ffe4aef0b10858fa95df1fff27b7858faa5df4da9335258bbeb1de1e8d0f2b8203c2e3e0b5f063f82dfcf1de1621051f5e3be9ede0a3eac77d35bc112a0b970f7b8307c2ebe1edf0bef90dbc2cbe4f6f8f6e95dbaeedf0a49060655dbe111a65c738e385e4418aa68730f9885b4c14a643af3cb950dbe2c42165ebeb7c20ac3c561ebb2a3d535be2ffe626f04e285a5c19ee16f7050f87c7c3d3e099f05cf8217c18be09672ee58314c16ea091f0b1087c3489961edd32e3967dc10de56b72ec6549be12f671aeb137c32b42ffe77f705e4828a42c521e2904948205c142e0af704fb8303c161e170f044785a3c3d1e168104b685db42f4e75cb062982dd410427daf068693fdc3bee1795211787b748f9543af8b269082afb5f5b4f3ba7859dc2d727c2f2e579c6bc1056547b3757826ecacf266a4b8d7c328c15760afb04568200c10264874b757c326ca8f616bb04dd828ac1a560b9b04fd8300c10060b5d065e94ad4cdda6cf72987572be19460a35053e9b0bc197a5309295a831f42cc60813045682aec2d76082b0515829ac10761e3b0fbd87fec18d609eb05cd87dd4805e1ef1351787b642dfa0acd2b1782ddc3ca21e250fc882ca413120da11f25836cc176617b305298594c3ca60bd3053987b4c3e660b7320899dd9c2fd1562f8afc82514118a0a3106e182832d45f0977057e85fdc845e1df6b117c7f841311422f8b3a91ddaf85f097b25a7835ead85f0ca33fe794f3c905e082b055d822b43d120a133ca7520be19461e070b7185a94805f6d8d1db05ff3e2d9a0cfd047e87cb412ee0abb04dd820ac1a56179b0fbd827ec6c1a6d0ea9e7c328c8b9e16e30f0385c1c1056172b0f9585bac2e426876a2e7c328cb59e082b04358366c15760afb04568280c129a17e305ae8594417f266ed05bb9b3dc3c4a71f4ad67d51ec2d7609bb06dd828ac1a56172b05fd8221c13f60adb050182d74cdda6cf704bb82bf476c2094d0b099033c2e721f14a067c788c1486088d04a2941d43eed774f8b4c9c13c14fa4e4f31a782362b69f0b1b0b8d92d3e10560a2b0b5d951eac69f0ca3040a87794154a0ca53ca7820ac3c0e16e3067e9653af29f0a3519465653e194616cd047e82c4c4672082b0555820ec3c76579b0bf05393e194617bd262783294b3760abb041587dac10761e3b0f038fb042c121f750b7182c4cfdcd4c4f86519b23c10560aab0bcd8781c2dc60cfd2707825dae09f0ca329c785ef4e71e097723c79b23c10560c9b0f0388a9c3e71478f8ef2832943e7259bb12fc8326ae71f0ab92cc754e3e146a08030b7d827ec14560d2b0b8d87cec137608d93af3955541159598f865185ef48d1e0ca52cdd82aec1376082b06958781c13f616e3060182d74ee1d468f86519b23c10561e070b7185b34c91e1f2d05ae826ecacf20c02b647c2c6c15761f590430966eac91f16cd0f9682aec2d76082b051585c6c3eb208611fb388d9c3d861f7704469fcd2ee1f1de5065288d9c3d8616610fbb8369414d223f91f5354c3e12ee28b50f9c82ddc17ca15f8b687c328c2dfa4da90f098324ce21e1f770442825145a160b76b887c8f9c1b4a0a690b998294c10e61661041c5383e194617bd0b71823f419260b130bf09603c3eee4c0f39958fa9c2e660a530b59821ccd01d4c0f84c58362c2ca61e53063987accd01d580f861887a12d01f0ca30b4c85ef43e3216e3067e98bdc12ed5ff7850190c1c18054ff785869c71aefef17ff3b7b8244411220a91060b87a5c2f2e0957066b82b5c3dae0bd70beb8269c18a60b75043c91d9c16ba082134fb567decb8e74b6b4fbc2234dece65c720fb992dc112d41f7840085e44dc8e1f312a9b82062edef4cf70f5382e9c3cce0d67047385b9c2bce082137a3973dac5ef0ab906d2829a417b15cf7aaf385d9ad9ef69b52da3533de2ffe4b77351899a54e32a0b750b10877fc2dae1f0f06cf8277c2dfe65e6bfbbc32b4183a161d31c285b64190e0d2b044d51dde3e1a6706bdbbc28ac2d360b9b266052dde2ffe49771c808314c1a0e16d706cf859fc3c56162b0bff834fc2c421edd06469102cbecd4977ac1b857dc111a4676b0bbdc1dc5815417786568328c2f3a09ed31c2830742dc60b130401519de10424a76bd3bd68c42fc216c10542529de2ffe7bb705ae9b1dc10f21dff0b6b991dad8ef17ff3bdb9bb4cc0ee647786cf8277c2cfe16ff33955a1de13560abb19a05c1de3f965ee70b15581de9f6e1f9f05ef835fc13fe672aa7dbc24fc8ecd77b78bff8235c2dae0dd723b35eede896e0879042b8297c167e1e1f061f878fceb6e42470fb0932dc115d75b78bc09374c3f96082b04d585d6c3c2242473a5b95adc2cde09ef04a2932dc115e3a590bd28b9caad6f0a712d9a92cdc92ca17310f988e85c2ea20a050b2085bc414320bd30f7296192996f6eb53ada5d2de17225b870f98592deb70e2fcaa25bc5ffc3bfe16d706cf8277c2cfe16ff212398cdc2ffe4b370bf79bd9c2ffe7437060c820642d720ab904549f4da966f5b3524b2986f410316337bf1b954dceb697d378f17836bc3ede172504a29ba4aaa6f16d306e992594dd6a0a5306a9824cc2d960acb0bb482674ef197e378bff859a41ad217412065836bccd2617310bf787ae418da09d32dc38254c3ede0cb304a28d45c3c5e172537495d0de2ffe08b906dc828642e521e2eac1bc5ffc2c424bd7045c836e43d7208790eff85b5c3e1e0d9f04ef859fc2dfe1e2f06d7832343dba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16030b8187c0c19061f63047185a9c1bae17d7054787e7c17be0d7f04ff859b41ada1e6305ff8779d20020c53054685e55c68230153ca788b043e59e3418f788a534115a1f2d0526832242d122ef30f4485915a28227fd1f5087f2c10560d9b0b3d8201c3bf20b230677858f42f061edd0b868300c4d9ad5811094821d41b7dd1418fa2833bdc2831edd1b3668506134217ff43208245472020c530f0385c1c3dae0b9f0f3f8279c1056172b2a9a8bbc42dd62af1163e619062ffed2415e2082714132e0b9f04b382a34410621e30422821bba4830d570b8f8339c82620a8d38c6826145205bc418bffa8104174e1e6706b38239c2dce09e70af387a1d2002476705aea110388830a3531f6611062e1ab0410b22b560590821f670b3a8b8139083284104dd959e4c9e5b041843385ae42c8a724cf020df07cf0f5a0418bff82a35bf021e97318387b5bbf0317ff48009c1dc7d42bb810b7fa1e04130a7c5b05a287d143ede1edd17a661e067a523af11e786ee064106164512a166e062ffe1fd705db85adc166e1f370fdb85cdc2f6e0d3705f3826dc156e17870bf38369c170e0c53480082dd48ece0b5d36e9a5603ab0354bf045165607f502164544c085c35ba0208610f08826ac2f56082b0695826eca8f589818b869d5d5ba0216090fb5823ac19d6082b0515878ac13560abb057d824ec11f60a3b20158e964daea09c10b6087dd4b376160d26d48200bf5030cad06869d5d59602098505f2820541246dd017f80858243ed608eb067582bac10560a2b0f15834ac1356086b058d8366c18b60afb0efd85aac3f36162b0f4d87eec1a361e1120158e964b4621781054c85b0446aa165104f694fb42f3a17bd05ac9626c18864a5aff80c328c10c2e6010f08820ac1b5617ab0fd582eec3c0e0a870515834ac2e56c1010b8d826ec2bf6172d1d9d825345be616e2e580e18042c8add0104308784413565479041585a6c17761e076080a7403ba03687b051b67406195a0ca30430832943c220dab0bd587eac14560d2b0b9585c6c17360bfb066d826ec2bf63b3b0f8a85cb5e002080304a6832243c6e0c1d2e6085b8b82030c2d06568328c2d9a16e327dd82a9410c217bd3fbb8784413da1fab1dd294fb3cc0309ab0f08821849f7586018651858243ed60ceb057585bacbbea082b0f15834ac2e560b1b055d859ec15f61f070fdd8346c2e0e16455a00830b42d9a16e327dd82a9459e9b401865185cb4467232610ef28204c100653ed0b9c858f41532163711aa82ae4e49a0a36f800c57d49dc9b00184e4837241b4d9001845ba00042ecda00190f88939410e180018bff9a8c49ffe0d3eb7ffca50c11594fff86298f6643c3e173f248351ffe2ffe1fff0bbf823fc19fe0aff05138589c16ae17570b078227c193e08df066f82efc2f7e0ae70f5b87b2495fe09151c808781c1a0e082b0f15879ac2c563ea11640832fc2c7e1edd1ece859d481fd4aff8fff901fc14ea0d750b1f99dfc3dba40ff327f87d142e1a557eb27fc3044b60a16090fb5833ac10561e2b0f35858ac6d4d40ff8b229b2fafeff1fcb0b15820ac3c56175b06758a89aceff164506089cdfaf6ff0ca304328341462fa16e2b9bfd8dfc3dba6cbeb1bfc7b743ffe597f05a287d1417de657f05b7555fe14423916b2bfcd9b42e1a164d308c565fe3ffe647f2a3f89dfc3e4a0a510f35825ac1ad62ba70415828ac3c56161b04f587cec3df6627f06179665c2e1a2e04b13fc28d410c2098906a685ef4adde0a993af3551fe14424e3eb23fc2ff414424e3f0f9282944574e170d20fa8b99cebcd407fbd5d82d742c8a57bf0fff828842c7d57bf8fff858fc3ffe7a3f065f859d4d97e5cbf0f7887824f87e1f45052887c94574e6ebf3f5f820ac3f9608bb1f508ffc4d98e246906b5889a43c5622e8bf5fc79acd47e277eb75fc28d410c22ae70fe582cac1056172b0f7585cec15f60c7b04c48ecec100617bd06a6572fef8b65f3eb65fc228c1a1a2e052a5fc27cc17e60a5304a987a2c2d960ccb20e99de342c46253906c19c3a2be7f0a351e0e8fa843c421fcb0615858ac12560b2b0415828ac3c560d2b0b9585cec12f60afb0f838276c127608fb06758341c2c760c7b1482858241ba2763f271f85c94169a1f7520bb858329c7f170d140b5d8fe1a920ce1143394bbcd4e97a3fa52f85c34b87d6a3f8fd88fa843fa2092b3cf6834ac8ddd7c3f8fff9c0eab87f39170fa293d7c2f2a79df0b9287c54907e665f246f9e582907f0ca3051a87bc414a22bbb04309af7c80563ea10fe5820ac3dd60b1b0b9d82becebbd6bdf8651828d41b561fab051585cac13d6171b0f9d857ecebbf09891d9d8353410260802bcefc7ffc185e5997283a82f5417de16550fe89237cb7621eeb057d926343de21f2505288abc43e2a3ea10f10830ac2c56092b3cf6828ac3c560d2b058285aac12760d070b1d87dd4121a2c2331175237e3ed60ceb0415878ac1356162b1f508c96452714f5f8fff9aec410561e6b0b9d82bec3e0e755f0617941d417de1fd10fd8821c414a23ea11e0892632eabf0ca3051a85c943e2a665f0fd8821c414a23ea10f1082d342c563ac9167a878ac19d60d0725f785822ccbf1fff0fe885b8417de7f350b575297eb762175ab92fc32b4194617ff0fff858c4148a531f0b8a85f94182a0d15358f9b27c2efe1f7f047f833fc15fe0a2705ab85d5c2c1e1e0f044f8327c11be0cdf05df85efc15ce08c90564858243ed608eb067582bac2dd6082b0515878ac1a56172b058d82bec2d0e1fbb068d85c1cb93e7abb05ae858fc2c420c8d32f3832fce53e6a9f0b7185ef490560802b54fc23f42f9a2df2b94fc7ffc185e16e10b5c995d42d5d5c9f8fff97bbad93f17ff06e487a9c174e17a70f338259c1ace0b6704738339c2dce1ee704f38579c3bce1e87338f9c654edde1766b38fd1d9c16ba17670b1095dbad63f1fff04c3837242c4d531f84d0829c42ffe1fff3cf78340416021701065087a8411e20cf10f438361c108e08c70f638209c144e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e6c4c8c228c2ffe1fff784882eb43c7a093d059e8349c19ae0b0f0f4f87b7c18fe16ff04ff85dfc2dce08790629a2244e4260c8d6b7082afc2ceaaa91040a85d141a8ac610d548d042cb286c49106108328c2f2afbe124fd82cd4126a0b5d06d08293418061e110b968224c501609210f66858ac6422f8910f1585a94734dc49184d591b2c77e1f8918f088a02c12421fcb1f5b820ac2e724274c448dc97c169df0918bff87ffd5a220915058a8e4043c0e0d070415878ac3fd6162b0fddadc454e220cdf06298577b6e2317ff0fff82ffc18a60afed388c7ffde6220c530b1385d5c3c1e0ae76588aac46e4be0d4ee588ca02cc0423db0f988c5ffc3e4e1ed704478279dce42280b1640832343d7e0c21220582d747b61ad118bff87ffd0a220bff0aef87bfc11fe09e7739085ee52dc18511cc889c97c119e0c8d7b08664463f720c8d5708b2447dc22f6110b0182a9c17ae168f05bf857fc2bced6e104df859d4a6860b5d37697b84610bef610d708c5f7dec21ce1186759fbf46f61f6118bcaa8d847922a61106109a82b4c230c213b3571847d3c2f9e16c08826ac1b5617ab0fd5820ac14560d2b0b9587f2c17761e070635826ec2bf6280b16289596c14060cbd42f08228c167a0abf7df0859d42f2a0b35049a83684149a172d0f668794459a1d8118451acf84127a0b3d055f859d517c217957df082cd4126a0da1052687844501609210fe5858ac1656082b0f1585cac15760afb0683831ec2e5a0c031cc587b347d6dfbe184058302c14a6165305e987b4c18425b46c5f0c2d74184249fad9f0f378416ba7d5516289d5d43c221fbb06d0878ac19d6160904308308488c5cde18bcaa8d847922d58162f085f04af9616750fea71786933685e186109638bf3c30c7f045f835bd18c21deef4f0c328c159ad6e1062687fc42ec64131204482aec1376082b0695829ac3c761ffb04fd8300c3f6a177d04708370c1462090ceb70df8ccc4b596e18bff877fc2e4e1f270b6b87b5c3e1e088f06cf82e7c13be167f0f3f85bfc13cef72105f490c4c176eda610686bc384130a17450fb7be38594c21ebf056690e342e5a0a4d0afa85e5546c217831e4889b33f1c317ff069f6e386123a1612ec70c7a243e2998e1c870820ac3f96cc61587085cb3e1c31e454bb06c3863c2216891bd3643861576f7610b966838613561feb0bad8784416320d490f60858247d6e0a89049c87c53eec345251930825247b0197618bff857d41a7e179551b08f24526c217c11405995cc3f96440b0526820ac3d7e0abb2c8564d8742c237b156b068d863d160d8b05298794c2da61fd32089830849a8dad618bff9d5d5ab02160962b0a95843d7e1675121769586159a66cae2b0c5ffc149a16890644825343d1226cd0f088c9841506178306d5895c410567b770fb7685862ffe0b5d37429d5d5ab0215ed7d3087afc159a438d0b9696ec4146a08ab04d58c9843c22402b04a682983f4c316753fb487b53b4c317ff069f87914191a8a60e530c5ffd24c18a618bff8a5543d7e82614930c5d141a8a1f6f463085fbb04c370771405bb18416ba0c2122057b1866f625b136630d1ca43d758c6186469785479221e8b06c58294c3ca616d30fe983084f225b86186568328d60c21f0304419279b90c30ccf4430dc97d41829b80d830c5ffc1786a3a10f5382e9c2f4e1e6706b382d9c2dce09e70af387a1d274269817bd0c2aec3d7609bb0415878ac1a561fcb05dd8306c13f62c5105019c7ac2f82423506d385d9c3c8a0c8d228564e863f4e725f4b9068e863d9a1f2d055d85aec3d7609bb0415828ac3c560d2b0fe587dac3db6083b0f1d87dec19560c1b0f3d85eac13f6d2a14d50a7a842c62e721392f8791418ee164705a78585c2f1e087704278293c191a0c212ca567a86195a17ff6d508223c2d02096d0bb6820dc2c7a0c0306e892634520a27c90670936a3b5432903579066a86195a099505ca8313ce4be1f3706e883033a5430cad6390a0a84132a0b953bb760a86195ab8a10514858a4108e0817057b8303c106e6e830f0c8791416ba17c10efb832348816498d0bfb6e2862ffe69e714059042c3c221dff0b9385b5c3e1e0d9f04ef85bfc3d7e0bb732e98dbfc2e320b5d069f83234cb89af21cdc0830db9e430ca3051a8a323ee4317ff0fa7b9c852e43a1414dc079c862ffe725f0fa771c8616420a4921867ec86115a1f2d0526b348419460a350f66858243ed608eb0415828ac2eb6173b057d823ec2d9a59bb0ba68200c142690c10f8a73486130a1f4570a0829bb6a430abb041587dac2c120ae104af8597c3dbacc20dc90c7bc43c12a6210b2fbf884130a1edd1c16826ec1a5617ab0f0882184179e170d343d7f8871c421e6b06b5820ac3c561e070f5d9d7b31c4321f10638826ec3e120d2b0bd5878434c4317c10b2f8591518420b450fa285b143dde0a6f0f6eb308412be92211736822b324431ebb04dd878ac1a561e7b04fd858f418060afd0f9785c34fe69cc218b3a995fb18439dc1055d85aec13760dbb0415828ac1a56172b05558586c12b617db0f03827ac17d6171b04fd82b6c3dba170d0651a4f05ef8209cd0b7185b8410ea1f2f040182ae42f7a724d05e77df0619460c750b70823f43fc20a990b71825342d4a09890f8a85a4414a21e650fd4829bc3ff21f5922c382f3b27830ca334868329410c217e10f8a8299480ea16e2cee0c22b43e5a0a4d064487a24129a1f4d0bcaa97041056547ad2e0c328c3cd6175b0b3d82bec100e1fb10f8a859841aa209a5054985b8c120e0a2b0b55823ed21820c030401949bc16ba163d065e8a10412be17e10afa87fd42cea163905919b23c15060d295c608f20412aa92c10f8582a2c14a609530f458312c103a0c6cc960e330414a6080b0bc5822d4103a0c41063687bd41716177504a985c2b19830bd30f198242c59c21775062487bd42dca0c411e9a82863718309f30af98294c2ca6090b06058222c2eea08b5062087bd3218308750b9c85bf341830cad065185ffd4282) (ReplayFast.packedGroup 6 0xd5f05af82b7c3bbe91f105f490c4ce42649d30f2283235adc21e5f0b3aaafc42e8a0d45063785bbd4fe20b5d7e288373c3c4adff10ba885d24d12a1f9176788222bbfe368950fc887c2c19160a530f2982f4c2c662a81208987e84f0a5a7f1845187b5413e60bf305298254c2d960ccb3de56afc6b286410b67a88373cc3fae1f15ef8bd14547e31ecd16289f55440ce90e0def8f17c4fa860c03065e829f5abe209350526835242e59d5f184058294c2c16166104da717c611460b5d0fee9f5543daa723104f9967242cc20a530f5e9e2442d9661ecc8f8e2184109de1f185f4b234416ba1fdd3eaa9bd0b7de30a71467887c0412220d11058885c443e2208170b4b8795d99e20be921899c84c17ce0c8d0f22b5b84bb4617c161788d7c452f257930f78b234416ba1fdd37a170bc62e8a1f17344a9634c11161f657678c594c3da60d30e678e21842c2d8cf18656bd5c417920a290b148211c142e16f706078283c161e168f04b685db42e1ad371063b9c97dc1e20836e878c36243de2b860f078c2f0c2c8a1edd4fb885fdc2ceadf71eac08b8133ee30ca355b88a10415761ebb0415878ac3c0e1e7b0b1e8280c180608fd057e85b8c12ee17bd055cbcdc356e309fb0695826ec5081f371b926859db66e30a213f9a74dc71ae20cc50590878643fd60c1b0415878ac3ed60bab0f5d87844151a2340c6b8f96c4106df5718538a4ec4194216a10f50833c41b0e08c704138789c114ed3b105f490c4ce42651d3064687915376208150ba2835142e8eba713eaa8a02df8a21fcb0b1582cac10561e2b0b9582bec1a0e0c7b05018300c197a0a7d1cc591fab74e3b47124cd9896d38e20afb0b7d87bec13f6082b0515878ac1a561fcb0f0382fac110e0c1b04dda3b4338e30a030601832f414fa47eb0fb095a6b68e30ca305ae8b1443fba7e3305dd87eec18f617c70415878ac2e56167504d582aec3bf61f0706758341c16561e11118082d1c2bea0a430bca85e0c4d9a0a4d0b96835242d9a16090b71821842c260947065e8789419720a592f0882cd337636d8b59d8b234416ba1fdd39189f82367637d55646874ec710c21646c9d8e96c510c20b4f043b8793c129e1f8f0f0ba56c59b62098531c6736c76b620a8d7f108f0736b633ea105469c1db2b63af2172d8c79150a21a5b185f4af4c42f921fc90414830a4182e0cf70ffb8203c191e4313390987f5c191a1e456b70b8ac416ba2c510fee9f55417761fbb063d820ac3c56172b04d5833ac16561e111180836842cc21e77495885d141a8a0d770bbb8369565623567053b6cac619721e25190c64ac6e4626530f158ff14414eed8b1646885d141a8a0d770bbb878956e62280b0fe5858ac1656082b0f1585cac15f60d07063d8280d7e620c02ec58c26ac3f56c491041585cac2e8a0d4505dd8781c2bf60d770bbb8280c18061e255f98c32f414fa398b0f3b832e41b4a0859188882f636e631e1106d0b23442e8a0d4506bb85ddc3c4a93310bc1835e412e61f7305298354c1216168b0bba9a25326631f4306688781411e60a530fc89314b7a63170d7a98be4c4132e1f1f191eaf0c4166df5318f468355c18fe4131208582614198ac9110b5b7e4c614e208a34f1882e3412ae1fbf04bf9fb4c86261e456b7087cfc2ceafe317e2883084dec5fe3185aea2344a12a46e2cf18fb344e4264313401882d7458a21fdd3eaa9f8cc17761fbb063d820ac3c56172b04d582aec3bf61f0706758341c16561e1106d088c042cc2fc316e18af0c42f6dfc3184dbaf0c63c8a8990ee18c328ceaea88d10b0482614102a174506a2b604410c216890521981d43c6ef001065b858dc3c4a1f4d0b66859d4197217950b71999442d521613065e96bc43cb18031fe28b7344130a08150ba2a9644146e1e370f129896d27a20abb0b5d87aec1376082b0515878ac1a561fcb055582fac183609fb140588c04fc2a5a311ec564f461946d1d104d5836ac17561fab0415828ac3c56172b0fe5820ec3c760bbb0fbd8781c17d60c1b0afd8a02c3eea0c031cc5936a42f023d8b06e0977b4178216fd044982433a3a39ad1057d85bec3df6082b0515878ac3f961e0705f58221c1836280b4768c8c0484520cad06518c784436e172d068c85b3410d216e3068eae38335a30a030601832f42f0687910f0883684ad361f610b1b85aa418a20cb90f2c9bf2c3ef1dcd1aca19162d91a1ecd184488324419ae0bf1546885f9c198a0b211a1882ec43cd60b6b0415834ac17760a1b16289986b51a31e457848723462beaf450c468c2d7458a21fdd3eaa9c8c4af627575371870347fea28d91049f7fd463ffe09a157a885d5dfb220c56d7a8c57d5cea1cf51fe2882d743fba7d5539189ec049111e7518bff87ffdb6a20cdf0aefa76442cbddb518bff87ffd26a21e0f044785e9c16ea0dc944c8877db26a31fff05e1b7545fb22177f7b087f5462c1220e70fdd775463ffef951048a8e4043c0e0d070415878ac3fd6162b0fddbe38418a68551e58882b9bf2a317ff16cc8247d12a209e706e49a8c52dc18951851f85d9c1b926a316b70878fd14a20b5d162887f74faaa0bbb0fdd831ec10561e2b0b95826ac19d60b2b0f0888c0574a290e1391887b34dc61ba518ba2835142cde09ef61288d59c2f9d8a51fa2885d141a8a166f04f7bf1442f9ec2518fc885e0db8a1fc51a4cd989ec5015dc518f129c26cbbd61f49242995b4c91a5f45186568328cfa86ce1162489042cb2860cbd0601b0e450f22659314bc87844af2698e150709366c1a920a890f0487d342d9a0bf50bfa820ac72f2569b04ad87dec3c0e09a50b9c87b05218216e30f3285c7414da7dd2c3c8ca02c12421fcb0615858ac1656082b0515878ac2e56173b0b558341c18f643bb2eed70e46a776707714057f6462ffe9d910b7fbd8433b23a5910b73bd8435b23725f0fd373646e4be4e94c6c8c5ffc3ffe1eff0fbfa96443dcde5918fffaac434b230dc905baa26430b2316a519b67e6462e8a0d450533a31842ccde9918fff85dfc16ea)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7b0fd8858243eea2c5104a8bf9a43e2a7f7f05a485994165a16e304099586c3ff9fe698651b3c84114a3ac105967b9a61162d7a9053a85d9c2e1a179560d4898c43f4e42350fe5830ac2c56092b0415828ac3c560d2b0bad85cec15761f07049d833ac1a0e163b0fbabb1a42c1216490f24baca43e29ec698f78a31a43f0a9ba8c634f51a5e8d33c916ac087f53a8d30ca30f458362c14a61e5304f987d2c139609d520e9859543fa21667503482cb4101a1e89175087c4c3e29a06984518328c145a16cd0b7187b8c2d4a0a636b948350c2f7a082305418584baf53b6291318826e42c8a0c6743d4c5d9c2e1a1edd59b8a6ea63fa21666f5d4c5ffdce521dff0b9385b5c3e1e0d9f04ef859fc3cfe16ff4c54b26a44c6216454cd4b36a4e0ee3ea0e6d4fe6a475e21fcb0b15820ac3c561e6b055d833ad40021f2cfcd4c21c43cd67d6f06b5666a614ea6a310b86a06a3935317ff6994829d412ea6a310b86bfaa543531f4f60d4c591503531edd6fb87faa6195a0be90590b8aa43de2daa90fe5820ac3cd61feb0bad831c410e208890f8a85b047d6e0939505476aa66d4e0b6b06958286c7b620cad05ae9ba142c3a34cec954eb2a41959e2a98656a52a4516216090fb5820ac3cd61feb0438ab2a7a9520b5d3742858745a2e1e18ea54cb45c163194a98fe5858ac10561e2b0f35833ac10e20a490b04662a62ffe0bb7739087914111a0be90bdcabd43a15317ff0f6bb9ca4134da0a9858c8786416ba161d37426fca61b4ead910f2282fa43f724ec7606863ca70b220988fb94c28d418c1b7298b2e87ff3ae5308ab0f75b1103ce53087905bab4ca38e5345cb20c1b4ca3f6531fff20c18589bb653169b0bcd96353d653cf2105966aca62ffe1fff0f7f87dfc16ea1ee6e994c32b4194617ff0fffad8a43eda08ed0676878f419c60ae3049382c9c11ae0ad7068785a7c2dbe087f0f7f857fc3efe1ee70629837244ac20afb0afd820ac2e561fcb0fd5b38a42e9e725f06db8fa8577021e1106869614c2c8a093f0f6eb81039c53431306dbb96c4127db6298fffad0a42e2a6b1f691482bfc2eae1e0f064f8337c2f7e0ae761e49eaecc04208c90564bf543a45317ff06e48272560021ea705d38799c1ace08e704f38579c3d0e17670646879153b21b429d8c4ba725879285c94ae4bd72418a6c029541485bdc2c3e88610fc76a0a7605290290fcbaff2416cdb029850baff242f4d9029c430a4e843c2ebfc8e014c283c3ebe886104a76ff274792efc905c0b6723df930cad6ce482254132a0d950f6382e5c3dee0c1f0baf87b7c2fbe1e810f3682db4189e165f59e482a3572423e517d906cf263de20a8d6878a8c25f641a3c9e6e4a0f238793e59172e460f270b9295c97ae4abc8418a6725f0627b67239b930c77392f820dbeb93098106c0a21843c8d95c98bffb1723cb931fff0f07a62238b93088f404461726195a0aed0b76b2183b393c9090efba1423d3930cad0bff87ffc17d2b8c9044a87bb43d8e0dc705cb87e5c3dee0c1f0b0f85d7c3ebe0cdf0aef85f7c3fbe1e8105b682d9c18a6c4c9526482c85b992d4c9054695f65fc427f0d0b04826a42e4a1f6b0475820ac14561feb0bad85fac3c321f15049c877a3b99357d97264858243ed6082b0435879ac151a29a6ea64c2a343fa2430cf264c2a35fc41a4c9f8c487cdb899309850662b03443e6db8c984d085ffda712d789762487a9c134e0ba70bd38799c12ce0d6704738339c2dce09e70af38779c3d0e17675e24bf125d492423575a482d7458a20bbb0fddbde8410561e2b0f35833ac151a7dc6f5a4ef5245f9e0a0341a4820ac3fd60abb38f587eec3c560d07412460d263c0ef7a141246f526195a0a6d4324820ac17761f7b0f03b5525ef42e148eaa4c5bec3df615fb0515878ac2e560c6b06b58306c3f560b190b8c82ea42f020dc1043882ec464b20950f0a4c328c146a0a030601911cce3d60dbd1cc585bf410360c1b04498324c14561e2b0b9687cec11b6d8e10ba661926195a1feb057d85c64123a0a02f524c7f2c2c560b2b0415878ac2e560abb057d8341c18f62c514124c2a34bfedfc49f2d88369b789309850662a14441b4dec4986568328c2ffe90490b7687d8c11c60ca706eb85f5c151e1f9f05ef835fc13fe0bff782485cfdcb620a8d0fdb7c127c5121fb772d885cfb209396e16484830fc178e15f70f0f8215c167e0a5f062b828fc123e1df72189bc624116dd7898fff833fc15fe0a2705ab85d5c2c1e1e0f044f8327c11be0bbf0bdf82b9c8626f1890f5b74e263ffe09151c80adc443c0e0d070415878ac3fd6162b0fddbd6242eae1e0f42a87d6262ffe0c530eff85c9c2dae1ed70f878223c1b3e0b9f04ef859fc3cfe09e7218982edde3131e4557a86c6262ffe0d0d4244a7225dd120b8105238223c3d1e17a70629b7223dd1317ff7d4482ffc3e4e1ed705cf8577c3cfe09e7218982edc191af8e0fd44c314d3512170d0b2f66a2613426ec70651b72243ec608e30bebb8a24111a1fb6f144c33141642c72114818f4a4dffe1608ee44f2425f2119c898fff82bfc2c4e17570f078327c19be17bf057390c4c3d6e0c8d16cc612263ffead097444b9645311347ff06a77a22701120c5370448371c3f2e161f0fafb7c2416cde089c43087e9c3c8edd08c044c5ffc17fe15df7b9077c26195add09044a826541b2a1ec705cb87bdc183e175f0f6f85f7c3fbe1e810f3682db4189e725f0f9bae4842cbefb21055d820ac3ed616096878a8c26130a0b450fa287bbd6a420a6eee84e2184199ec90942846b4262ffe1fff05c08291c3c1e088f0f4785e9c18a6c9090efb6142710c20a4efc84c247c147e0c570efb90c4c111a08b6e484c29c41146d2090578827141b8a17c5054b87a5c15ee081f0b8f85e7d1c1243137b04832341a6d8e09c43085e3bec1343133909834dc3c8ad6e15d04987f5c3e2a3f164686e8262e8a1faf0afa95a4c3f2258d305bc85dd4efb20972e904efbc4192a0a950b4a87a542d8e0d970bcb827dc143e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7b7f05d86be67033237a6e7ccc5ffc3ffe1dff0b9385b5c3e1e0d9f04ef859fc11fe6a3145cc82a3563319b998bffa86a3d73317ff0447b9ca42f4d8b998bffa066565320915058a8e40418a6d3290f038341c3bfe17270b6b87c3c111e0d9f05cf8277c2cfe16ff0f7f8279c10561e2b3518879ac3fd6162b58cc8fa845ade0871620ca4aa43e9db1998bff82edd9b221e45064682fa581a181998fffb586419bdbe998bffa5a65b8320dc904e499a543d4e0ba70f338359d583196998fff833fc15fe0a2705ab8583c113e08df05df82b9d87922d990f6482fa55631b2998bff87ffd7a32177f0fbf823fc19fe0aff05138589c16ae17570b078783c113e0c9f046f8337c177e17bf057394f2d87922d99699482fa41aea0cbf598caac641642af194a54a82643cd6e09984158be9b413308714f8cb52a43fd6082b0fb58e05b3e33602113d387eeb5e331ef16b8c82d74c0421fdd495875c677632082b0fe58da9c16d60d2b050d8f6c376331e6b0638821c41112f418d58cc7ffc3d6e1e450646b034366331fff04c2833141a8a17450f5b82fbd18c20b6ede8cf1ca5a152dc196b0ca9864130a16156994aaca4cd2a7195588c87a9c174e1e6706b385b9c2bce1e870bb3bc4641b4ef99166c87c4662c62c818d88cc5ffdce526a310eff85c9c2dae1f0f04478367c173e09df0b7fad864176e0cc56c0c87d3b6c33ca617390758662ffe15df739482d9b4c3317ff510c87a9c174e17a70f338259c1ace08e7067385b9c3dce09e70af387a1d37d2bf28d10cc5ffdce52088f05cf87bfdd751dc198bff82ffdce521de6d60cc279c2bce1e875f947d0663fd6175b058c87c542d8209391f5b710662ffed81905c28bb0c2fddd819ccd4ad8a4162a161575d4720662ffe1ea705d385e9c3cce096706b382d9c11ce0ce70b7387b9c13ce15e70ef38314d37d209850b0a83314168a1f45699493a542cce0a67053aa40043dba657ecdf4e4fa56c52263104dc8591418ce87a930bbbe6a327d30a750f3a85d9c2e1a179560d4898c43f4e9f690f78bf3a5d3d217c1211a87f2c10561e6b0fd885a4414a20a67062285e0c2bea47a17a347a7a6194608710f35825ac1ad60b6b2af4820ac14561e2b069587f2c12b60bbb0f03832ac13d60d7b046d87aec3df60a1b162885c65ee52eae90596b0ba4111217810f8a82a4c75d1eae986568328c146a2ea104a687a243e2a0c930ffe8247418f9c2e98651828b51e51fce9d7b48bd54195a0ca30fe5830ac2c560b2b0415828ac3c56172b0f3587fac2eb60abb057d8356c1a0e0c7b06388b14419120889058c82cb43e2a0a930b82879942dc60ce9069cafda613da0dbd0ffe67da7f6d2cf6957b4c5f05dcd1cf6986e8858243ed60ceb0415878ac3fd6162b0fdd8b145a951fb69e9b4821c43cd60b6b0415834ac3f960bbb050d8b1447b61d3698651908d43f960c2b0b15824ac1656082b0515878ac1a56172b0435879ac2eb6173b055d82bec127608fb06758341c2c76) (ReplayFast.packedGroup 4 0xaab0b4d85e6c17761f7b6d9487bec14f27a7704328270c9b52bf690b71697670332160904e887e945ce20cad0651a06643fd60c1b0415878ac2d36179b05dd87dedb6521efb053c85ba43ed20c8504f6936a43d863e910ffe63b67e9b2e0d90ff58206c18360a1b0415828ac3c560d2b0fb58256c10761e3b045d831ac11b60b6b666ca06643de217810651a06642fa20bb11c88889a43ec227cf0f898799399b3160906e889e23e9b38199586c82945d1b21719058c82ea468ae17810415837043cd60bb0f46ce066414360d2b05b58bd541761b0d9c0ccb8365c1321feaf06ce06647b61a0d986568328c3ffe0a3540cc87f2c1856162b0595820ac14561e2b0b9587fac2eb6097b057d8356c11f60d07063d8e40458a21719058c834a51cb20bef66ac82dbc175209a904f6833a42cba1ffd2984831f43e2a166304a4879939ab315f5045185e542f06e15953f88f2443d160d8b05c58294c3ca609530f8587d2c1396170b20e985dd410460cf506a18cb43c2b30cad40cc8255418a247a129d0831b42bda5a9d04f6832f56e518e5986568328c3ffe81993aa285ba43ed20b6f04f6857b4123a0da90ffe85bf43c26166304328fedc679db2598fffa06643f0a0c4505f782dbc933226795a2c87f2c1656082b0b9587fac18f62c513aa26d1670332985905ae980843fba0bbb3918820ac3fd638810f0c66167033245453aa28e40410360c1b0515878ac13d60b9b046dabe643e4a37fb052887c541312))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e6706b38579c3d0ec0d106d36c4e62ffe1fff561caf0e5cc721ea705d38799c1ace08e705738279c2bce1e876914a2e64151abf28eb1cf3644151aaf20f31cc5ffd5872bc39711cb0f25a45266953518b9ca517321dff0f878367c13be16ff0686a6e63c473ac394e1caf0e417d2be99461c6f0e63ffed0a90bab670e63ffeeb990f076b0e63ffedc19057f630e63ffecf9974c8b9ca41aea0cff051382d5c2c1e089f064f8237c177e17bf0b1f832fd56320b210b86a066564b2a0d957ec82d74c0421fdd05dd9c8c410561feb1a676bf67afb239010f03820ac3fd6e0d8ebece066565328ed924cc899e530b2454552ec87bc454fe0cad0651a0664196224810bc082c643ec21feb060d820ac3c56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe9392f9509c2ffeb739068a82c544c6253cb594c82fa4e4bee72925c26dce73872d329053aaaca5f652b13904c287854122ab2990686b2ce5ac72c3c8e59cc7ffd58720be90662a74e419fe0a2705ab8583c113e08df05dfb03443d6d9d398bff9c654cd2ab9393518b9ca43bfe17270b6b87c3c1b3e09df0b7fad864176db939d61c87a9c174e) (ReplayFast.packedGroup 0 0x2dce41a2a0b15131894f2d6532))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = true) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b49 : f 49 = true) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 16, 65, 77, 85, 99, 121, 131, 132, 143, 155, 193, 200, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 5 ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 99 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h5, h16, h65, h77, h85, h99, h121, h131, h132, h143, h155, h193, h200, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : assign p 49 = true := by
    rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b1 b2 b8 b32 b38 b42 b49 b60 b65 b66 b71 b77 b96 b100 b106 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x277007743dba0edc06dd0d6ec15b805ba1cdd066e026ee08dc00dd07fe87d703d740ebb0dae05ae80d743ab81abbc0ab812ba015d0f2e072e819761a5c0a5d012e871703177022e042e801743f381f3b03ce0dce82e7407383b3be0d9c059d04ce806707a741d3b034e0d4e82a740538393b832701274113a009c1f1d83c701c74363a0b1c031de1d1c0d1d028e8247004743c3b070e030e828740438383b830701074103a001c1fed83fb01fb437da07fc0bedf80fb06ff43bda0dec0bfd02f6c13d803da1eed07760376e1aec0aed017680ff073b60cec04ed0476803b07db783db01db436da0b6c1dfd01b6c3ad81ada056d04b600b6e1e6c0e6d0336869b029b60dfc026d0e36831b011b7c10d800da1fad07d603d686eb60bac03ad0ed6836b016b704d600d687ab41d580d5b0d56055680ab43958195bc0958115a00ad0f96079681cb605fc1b2d059680cb074b706960296824b402583c5b07160316828b40458385bf830b010b4105a002c1fcd07e6c0f98379a0bcd01e60ee6e0dcc05cd04e6807307b341d9b03660d6682b340598399bc1998099a08cd00660fa683d36074c1b4d05a680d30753706a602a68253402983c9b07260326869341498049be1c4c0c4d02268213001343f1b07c603c686e341718071b8763036340b1a098c018d827f07a341d1a068c1a8de0a8c028d0e46832301234111b00460f8683c340e18361b82c300c343a1a0d0c050d8243004343c1a0e0c060df828300834381a0c0c040d0406c00183fea0ff503fa0dfae0bf403f50efa837d017d609f401f50f7a83bd01bd786bd02bd405ea1cf40cf5027ac11e801ea1f7507ba03bae1b740b7501ba875d035d60574097500ba879d039d7c0ce834ea0a75013a0e3a831d604740875003a87ed03ed703da0dda82ed407683b6b06da02da826d403683d6bc1d680d6a1ab5055a015a872d60cb404b5045a802d07cd7079a039a86cd41668066b0e9a00fe834d40a68126bfc02683c6a0e35031a0d1a828d602341c35061a810d020d7001a0fea83f540fa837aa0bd580f5077541baa05d409d5e01d41ed5076a81b506b5415ab016a0e6a8335409a811ab803507d541eaa07541b5582d500d543aaa0d540555f04aa00aa879541ca80caa1a5582950095438aa0c540455c10a800aa1f9507ca03cac3728172a03950eca06caf02ca04ca806543d281d2a069586a502a54052a1c940c95c0928112a00950f8a078ac3df80e2a1b15058a018afc3a281a2a0515048a008a878560e140615050a808507057060a020a8205400283fcb07f203f286f9417c807cbc3bc81bca05e504f2077e807961ee40ee5037286b902b9701720e728339409c811cb0072037e86bf43ec81ecbe07641b6505b280d9075941acb02b204b28059415f83ccb83990199434ca0a6402fd80990719418ca04641cfde086400650fd283e9033f409fb047e03d286e941748074b8769036940b4a01a41ea583a901a94354a0aa41ca5fc1948094a08a50052079281c961b2400fd0fbe82c900c97069202928249402483c4a0e2583df01894144a02241c25e0c2404250412800907f141f8b03e20de282f1407881b8b817101df436fa0b7c037d8271007143d8a0ec406c5f0d62056280b143988198a04c58231003143e8a0f441d7dc1af80afa097d01a200bec3a881a8a1e7d02a2073ef04a2033e805143c881c8a0645869102914048a1c440c45c0888108a00450fc207c2c0f08370a0b850d3e01c2fc3b081b0a058504c200c287a160e840a7d013e86a102a1701420e42832140908110b00420f8283c140e08360bc1608060a1d05068202828241601041e050702871f01817063e0502808143808180b02020402800143ff01ff3e07f81bf905fc80fe077e41bf302fc04fc811f403f03df383be01be435f20af802f9873e033e409f208f800f9e1f780f7903bc86de02de410fb01bc003e875e41af00af3825e005e43cf20e780679869e029e404f21c780c79ff023c043c801e43f701f7207b986ee02ee407721db80db9c0b703f7a09b900dc0f5c83ae606b81ab9055c80ae072e7832e012e4117200b81f39079cc0e7036720b39019c0e9ce0d380539049c804e078e60e3806390d1c828e008e7c387018720439041c001c87f660fd807d90dec82f600f670eec06ec8176413b003b30f6c076c81b6435b015b3c05b039b20cd9026c046c803661f580f5903ac83ef06d6705ac01ac8156412b002b30f2c072c8196434b014b3f012c0e2c8316408b00f7a0859801607e641f3207981b99c173007321d9906cc02ccc133003321e99074c034cf0d4c054c86ef4053039320c9981260226401321f180f19c0e3036320bbd01de0edec163006321d19068c028cf8246004643c320e180619050cc043038320c19020c040ce00181fe907f481fa06fa60dbc0be901f4877a037a7817a027a403d205bc1ee90774c0dd035d20ae901740e74e0ce804e90474803a07da60f6807690db482da00da7f0eb404de835a40ad012d20169879a039a40cd201bc0a69c04d03d7a1c69075e0634811a600680fa903d486ea02ea780ea076a41b5205a809a900d4c3d501d5206a90d540554e02a81ca90654812a022a600a81f29079481ca06ca7c1650065206bd0d5e0e94834a60abc05290494878a038a703140514808a43850057b0e5e065e812f411780853c105000521fc9005e07e487cf607c81bc905e480f20772706e400e487b241d900d930d64056480b2439901993f02640464803243e901e92074986d202d2406921d480d49c0a90129201490f240724c0c9034920a4901240e24f062402248212400903f120f8983cf01e2437120b880389c3b101b12058904c4039ec3678167a01890f440744f81a206a24151202881c890644c09101112033d00440f84e0f0807090d8482c200c261d080d0902848242004278782038240c120a0802090e04c18100812080900040ff8e0ff007f10df882fc00fc61df00df102f8827c007c7f87bc03bc40de21af00af10178c39e019e204f104780e9ee0d3c00f10fb883dc01dc436e305b801b8875c41ae00ae3c12e002e21e7107380338869c60a7002710e38814f031c702380438801c412783f6307d803d886ec417600763e1db00db102d8826c006c43d630758035886ac415600563872c032c4096208b000b187cc03cc40e621b300b31e03301d310698814c024c402630f180718818c414600463870c030c408620830003187f403f440fa21bd00bd1f80f4077441ba205d009d100e8c3da01da206d10d680568e02d01cd1066881340234600d01f5107a881d406d4782d400d443aa20d50055104a8c027802a21e510f1e0728e06501a5105288094071460c500e3d0228821400147c0c78347a1b9101c806c881646099001910f4883a401a470d48054880a443920192302480448802443e201e23c0e2036220b11051e0188874460d1005110488804407847070803088284404203823060802088204400203fc3f83f801f8437c20be003e10ef0c1bc00bc209e100f00f70e0ee006e10d7082b800b8439c3067002708238401c03ec3c1ec00ec21b6105b001b0875860560096100b087980398703300d308298404c038c3063002308218400c03f43e0fa007a10dd082e800e843b4306d002d08268403403d4383a801a8435420aa002a18728008f4194204a008a1e00a01f21079081c806c8416430e900690804843c400c4382880088438420c2004218208000843f820fc007c1f86f002f0407821dc00dc102e0c138003821ec107600360e1ac00ac1016087300330604c008c1006087d0070f7830f03d040e821b400b41021ec06800a82094100a00f20e0e4006410d20829000906083c1c410620811002107c00783fba00410dc007ee81f760b8003810ec083600160704c00dee806043d0017bb0740034086a0407b81503c05003bba1c8103800d8082c0603001d01068081400377704800080878041c000c0305000100870040bb81803ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8905d08760417221f2b04e2822ac4f61362984438e4024c531deb1d14c22ac3e5626709914ca12475923c8915e48bf241a560d6b04758da2474e23fc985c887cc25f9309eb1be4c5c1c72021e0d15444af262ffe1fff0fbf823fc471216f11b44834ac5f122909060887c6c2fe20aab0b7587cc27593162d0bff87ffc631239011aa487dfc11fe2e89049585aac1a561eab068d825ec79a215e904f4857f413fa0c1d05ce823b26a933a490b78889242cd61e6b045582aac15d61fbb0f068e622749309eb0695831ac44930c110fa0878346e2235d118c48e402509309fb1f58834ac12562e8897c4c31ac2cd627898695822ac18f6171b148448e263bd625f104558d6262cf63cd092c4c5f8c105939898b588a62610120a2c98c4c221c11561f2b1744c7d043b0136898635823ac7e613a89854982e8a55130ab10575822ac7ba13c89863d859ec1a5608ab0635823ac3bd620b09044c25ec3d5616ab17404dc263d621793052987e4c2ca61f0b0fe9825d42b1a16709284c23443f521ff89484cf3446d0209e89084cd1442f753e098642857045e6208d49304c31ac2cd62a098695822ac1256171b1604c27a468131fa90ec0490262b82165104184a0262daa1dab06358346c3db60c1104f4857a43d1226810f9582e8411560a9913d8497c613d61deb0695822ac1a361f2b1778c9a0413d136f1979887d542b822af184408cbc62f260a5304a987e4c2ca60d530f6587f2c109623509078c2f2c3f961f930b298312c2f1615ad059e877b246e30c1105b08e5c45e213571845587cac3b0139718bf8876043e62092b1f38c34ac11d52e7185d485a926ce308a50bf2499c612c21d809d38c5b543b560c6b04758346c18221f310bf885bc417421deb0414822ac15d21f2b134049ec6110e39010bf24aec618220aeb0455859aa7b630b8b0ad64b6c62ffe29b10b1c824e4169d29b18bff8579c3c7208669f58c77ec11560aeb0f9882c44154209fb0efd85fec1a5608ab0f55827ac15d6096b1058c5bc47e6320910f984bcc63c461df30ff987e4c3ca61d8b05e58572c5ca20b231ea8494c614ba15ac9c98c26341745293186aa82d5416ba1dc112084b8c63c4628d106aa82ff42ffa1ff31118c570c3ca615ca9618c304418d60a6b069585cac13d6081b0f0485bc25fa308830ad64df462c6a0d5505058af4618a60bf299e8c7fa42b3123d18ef4829627ba3166b0bdd8e3026ba316f1146085fc42f7634510b58487463b762fa10b784bb46185a36d18bdd87eec11560aab0575879ac61213cd18b16833743dba08ec9268c58b47b2209229468c5d74110a0d550ef987fcc3f261e530ec582f2c2b96235197288f54615261dc305e18310c72a30d030ad64a5462ec63151845e823b242a32a910b164f946195209409728c788c64a20ba305fe85ff42b853251864987e0c3b853c518b9585bec2af93451845582baa48a308bd0bb14e1463c16090b0fc98314c3be60b8b06aa89e4614ba095d0ad64ae463dc6081d04de48e4675221d809ec8cc64411da159d043e8208c3dc6176298c8c58b41246081d045e8208c3c2617629d48c7d043e612a918b6e8237411d92291859887fc42fc92c91925085eca69230c110bf88760451231f4104584c2462d6220918bf8830427e231f411788c5bc46e231d811388c77ac11561f2a9588c31ec2cf60d2b0455831ac11d61deb060885ac42fe216f09088c7e4c2f653e11863d859ec1a5608ab0edd89e84105932118ee082202442315a10b784f0463dfa09fd05f6826f2482308811c08c56b45023095306a98212a402309fb0bfd834ac3d5609eb04b585bc414120c1091f0c2fa41a313de1849189d047ac135e19dc08be04448226c11f608bc8461422961049c8d38466c13ae18eec8256255c316a904404cb8613d60afb0b7885d842af934e18f588267c10fe16709470c58b41246163d0f1e87bf25ec317fb1ce087aac1412096b06084cd865cc21e0d06164f5862daa0c6b0b5d830441412084c94b0c7ac42ffe0b9f0b3f859c25cc31eb11530859c43d8e32609530c589c64c31e0d05a683534145a27a1045587cac6f4222a11e90827ec5f430d2b04f54de8610421d8093d0c248c3bd6088710204ce86171a176291d0c28b42bfa09fd1ad0c778c162617629cd0c77cc17e61f9306298782c14160d350bea8ea862b7a25c09550c782c65431f93060548a863c1a28a09e50c314c12152ca18ee482c62694308ab0b8d492863f260a729c50ccc841a6928a19d90828b261431eb1047b87fdc2ce12f218f588587c3ebe16709d90cb8847a412b21864182eba66431e0b1190c7e4c3be53d21849182d341a9a16f105c6828242ec60c11124085c1a5c4315eb0ef585fac2e5608ab0f5585bec3e560a8712104d0863bc617629210c58b412460d4d0bb18778c2bfa1efd054e8c2042af93bc184408354c12a533c18491827ac2e0e16f11ae0c23342ec525c1849e87bf2738309fb14e0c34ac13d621c184c485bc27d831eb104cb8355c2ce126c18f588259c19ce16709960c31ec2cf60d2b0455831ac3bd638c186088a306185a0a2d04c48fd06141216f097a0c5c54152a234093a0c34ac768317070bb14ad06116a1ed5065a48d063d6239410b3887efc12fe15ac9ca0c7a7c3f3e15ac98a0c58b43c3a0a950476822d417da15bd0f7e4a9063c1a094d0616489063d620d0d044f859c268830923041687ad42cfa1f611020c5d8c7f030b8d0b784be063d62085f0abf859c277031eb106228327c2ce123818f58828fc1a3e16709ac0c7ac42e3e08bf0b384a6063d620a1f05af859c27d0315b50baa4ba0616c21d809b40c24ac4d0308c10ec04ea062c5a1fa904348760411da2c818b5587aac12f524818695831aa71030d2b04958c2061ac21d809040c7ac42ffe0b9f0aef859fc760308810b388294c2ca61fd29e80c7ac43ffe0a9f05df859c2720309230bff87ffc44021f7f047f82bfc2d3e17bf0b498264c2ec52201849185ffc3d26159305c982ffc2f3e30018f3f87bfc2ec5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x815060a8285412be080d0ada8e6841aa939d58aca856b253ab0ca905548904243ab08810ba987e4c2f2536d5865982acc3f260c530ad987ecc47c13cd58fff89a5417ea2c950bbf8789c2eae0c0f054f8337c3c9e0bef04b7884543ffe1e3f174a85bc473522e5492aaccc8411693955971c832ca52ab162d04fe857f414fa3150972ac7ffc18d609fb060885e843ec209610bb0826242d420caf12ec8760417b21729051282064165623e50b9582204107608bb0ee0881943ed215f5065982e0c3f2621e50ad988f425d2b1fff0b6a8e8524d2b1fff1e4a8b254181d3295864182c5468493c95938a8b2563c1a3895124acbc542de1389584f58a2561a560d6b047582e4411612f1584c482584544927158fff85dfc19fe1e270bab82a7c19be0bbf0f2782fbc12de3e15108ac5d743c7d3e158fff85b5453ca16f11d0ac27ac3bd60d2b0455876ac18d61f2b060885e843b020ba114bc82e0410320caf05ec85ca4144a088111f2c214c14a60c530b29859cc3b6623d094f2c7ffc59ca1e3e90f2c29cc3ce61f930b29832cc2de61f690bc085be245cb179318a28da9259cb162d049187ffc53520d2b0635827ec18222a850bd087d84131209610bb085a84157e25d90ada8760416561f2b0b5585cac11561eab041d822ec110e097b1032857d4170621a50fb185d8c3c260b431f3487bf240cb162d11348b09410a937a5844085e4c10a60a530fc98314c2ca60cb30b39876cc16d20a590ae4877a2434b38a51a52822046d4b1e230bc98294c3f2616530f6587f2c4e492ca5864982e8a694b1dc11252c5a5411a938a58f11877cc3fe61f930f2982f2c2b96272585d18ec9619261dc29592c56d4192a3211046a4f4961156167a9692c27f46a4b15fd1292c2af4197a29258bb1821f411d92125865987e4c2b660a7311e8498961a561dba9d12ca3a4189d2a2586168c89675d21dba9112c2f4c2ce13c258f50859c2584b1d9d04fe4d0963d622e451be28bf142ce216110688879d25f8b158d1ae24df163e16088b0fc98314c179609cb11224f71619263a8896e2c34ac125535c5864187a4412e939c5849183514168a0a5f05c782e146d8b17e51362c7b6c4f1215da9562c77ec694209e89162c79943b853cc59e688a362598b09eb0ef5834ac11560d1b0f95859ec7e8b3cd116044bd163b02092b059585aac1a56172b0f558346c3f56097b0f708f3443b5209e898a2c7e4c15261ecb0ee14b91617a60c330fc98354c3d960c2b1122cce145ca13c458495827ac3b020ae10b784e1162f262d590fc982a4c16062f858f6582f0a6f0b1edb0b5d876ec4ed217e499c2c2a4c16060bc29ec2c7b2c2b961f930f2985e4c3fe63a8498c2c32cc13661f9306a985e4c10163a8591ac82202550b33b91ddc82c543c1a1fff057f85a7c2dce3f050f2788216170a27a89f82c5d74110a27049b82cbe8411d527058fff85b542efe0cff057f8789c2eae169f066f85b9c182229f904b78561449d216f1142488dc4791209eb0af5877ac2fd60d2b0b95822ac3d561dab0f6d82b6c117615bb0b7d87cac16760a871c8082e8452f21d8104e283304413129f9845c8cbe43d0a24e90b78827ac1a560d6b04758ff2265f31fff05f7893e43ec20b611788493e63ffe0abf0ada89ce452f20caf05ec85ca44ef31f6905b487704179208811a348254c1aaa0d53054a8b1a252f3176106b08bc4242f31fff0f38855c45cb20a050f4285614170a09e510ac8d8e4182215a11d1c85a847bb233b91ddc878343c9e175d1edc4eee63ffe1e0d06074cee63c1a23b98fff878fa7b731fff058a878342efe1e270bab82a7c19be0abf0be782fbc2b6a17d90462857244e7208e905b4877042e5208810bc98294c3f2616530bd9876cc47c127398659826cc3f260d530bc98202c64220cd49a9cca4c42b5a1df30fc98762a62731653109cc7f4c2ce13e398ef98b8e63f260bd29b1cc7ffc3c1a16e69d1cc30442b420b610470882242f4216a10ec0824ac3e560d2b0455827ec110e28d9062e87ffc7bb235d90f068793a7bb31fff0f06825ba6bb31e0d12ecc7ffc2f9e0caf05f7823142fb215c9051285ca416d20cb3055987e4c18a60a730fd98356475420c98946cc58b4124615fd04fe831f42cfa295093acccd641a313b59864c8ad665f320ab299accb24414b123598ee0826543ea92d598bc98294c3f2616530f6587f2c5ca121598fff8783415fd2e598f068ce626cb31f930f65499663c3a08ec9d2cc58b412463cd10afe827f418fa08ed045e830742ec615e90b838fe661a560d1a97ccc314c3f6537999e68827a458122e7095ccc576c2fc933998fff82bfc2dce0c11142488dc46d123c890bf88302472e20d2b0f98833041ac20cdb049d87cec13760afb0b8382bac720208ab0aed882662fca2b191d8c4bc6642a215fd1268827f27633231917344ac6612461f130b6648c662c5a37e904914b4662c5a092315888cba42de22de906088c7a446e20c091cb882ac46d120cc106b082bac1a5608ab066d87cec15f617070aed857d42fca37e9868985d8c2d4a1f430476855f4117a1efc96f4c59ac4dd208ab066882bac156131e986088ba242fe2092b1f3885ac24dd30c6b1d74c34ac55d3092b0ec04cba613d60d2b047582ac43e8237109274c79c43ea22d689474c56d4192a0d549074c58b4124615fd1cb4827f24ed309230b6a8ada65952082c99b4c5b5414d628a90f354b5a62daa29a9069589ca272d30be30bb18209410fa3e69865e823b25cd30c750efa4d9a612461589058985f9417c617629134c58b43d3a08549634c212c2b5934698ef98202c3f260d530bc9826cc11021dc11bd4c7ca43ed127a98bff87ffc64521e711e5487dfc11fe096118d48e6a61a5629a98495899c2635328091e688faa612f61d810f5585aaa4d5317070443834ac1156358914044f2a6191234a89654c5f8c109934a993148dca41a5637c89454c5cac15561ebb0fdd8bca6109a082c9b94c5b544e531dab0635835ac11d61edb060887cc412c2) (ReplayFast.packedGroup 6 0x17690695822ac19661eb30edd87e4c3ca60c2d051682f2c2b9627fd0f3889e841026080d109a4d88e628631c31e118767c171e22238b108e71278473dc314ce828b43d1a2fdd0b1085d3c3c2e0a4f04278320c101a0b15106e8bcc454823a249ee1ca034185a0a2d14e1858844ff929c390428980a63870b110b88823c42dae0c8104b882dc4122e0b850b108fac42d6208eb067582bac2dd60d2b0b95822ac155617ab063d85c1c11b615db0f8d8f34441d228d90bf2827a419b215e098a1c25a46dfa3843062b8d10a6c8708eb0575834ac115617070bdd877ec47420c2c9a21c2c7c4c0524439d7487b6a7087092312c183514168a1597124e85f943db615db15c1c34ac1156092b05758de846b072e8905584960e12462603050882c442e221f8706ab85b5c17ae0c83040682c544afa1e8d04c6828b43b760bbb0bdd87eec1a56172b045582aac18f617070ac387a1c15d60bfb065882d9411ca36031f1a82c5c58da176306a6884f26c07233d0f114980e5406280d06164a80e4406280d05164880e4ffa2f6114708c00c11ca380392748cba42de130039bfe85bc465d20b65124e4dff62d123cd493fec248c2daa1ec104108de8412561f2b0695822ac2d761deb042685bc42fc615891a0e4dbf63ce209710ab88a674185a0a2d0b0482e3457ba2f7d04918e5f45ec21f1314708f7825efb09231bd0824ac3e560d2b0455827ec110e28e11abec35342ec5257d86418b1f272fb2fdd0ad382d9c19ce09e70ef382e1c637a0d4d1a3e8c9f63d1a227d86418203458fb0b151fee4d1f63c4609230516876ec17761fbb069585cac15560c7b0b8387a1c17f617630fb18b1b418ce0c83040682c54667931bd8616876ec17761fbb069585cac15560c7b0b838561c3d0e0bfb0f118248c1906080d058a8ff743d1a098d109e85d8c58da0c67199ecf8d4467b0cb30f5987e4c3ca60bcb0ae58a4f61746313d864982f0a427b162d0f118204c17460bcb0fe587e4c2ca61ecb0bc58570c17060a430449856b410fa0ced04764ff766e9a20dc97eeca6746fbb0c2d051682e344db92bdd8fb38a6745bb923dd8695824ac6f412ddd8616828b4171a1f3f136e8de841a7e1f2b04558db761a9a27a0936ecbd847ac228e10695827ac7a413cdd8695859ac125608ab057589634116130dd862985f2a41bb1e2312ae8ce1417860c9305d182f2c3f961f930b2987c2c16162b3492aec7b2c5e6a09ca94aec5ffc3bfe08a70f6b82c3c173e15df0b3f8579c3fde0b3f12ce8770411021793052987e4c2ca60c4b0fe5820343c46207511728220c179217150ef68210c1a7a0ba292cec7834453a299d8edd85eec3f760d2b045582aac12560aeb0f358de846921229d8bff820345482251d04df492762ffe1fff1e2687b042e62391d0bcf823fc2bce37a1049587cac1a5608ab0edd877ac45d9251d8ada8d732723b09230fff85b54783a1fa3057f82f9c6f42092b06958c8762d761dbb18464f0761a82341c960ecbe843b75341d8fff89d346f42092b059587cac2d560d2b0b95822ac3d561e9b0edd827ec3f56091b0bcd877ac110e097b147089bb43c9e0b8f11764dbb618ba15fc9376c7ffc79da096f0bd788bb6449a0c2c9e76c7ffc7f5a177f0f1385d5c181e0a9f0b4f82efc17de1e3f0b7885d7412121eb10fff85e8452f20caf05ec85ca4144a1f69065987e4c17a615b30539859c414b21de9040c87a844bb12c6d8b1682af43fc61efd0afe85fb4153a08ec9fd6c248c185a0a2d062687a34735a0c5d04fe857f416261de316c685d8a735b26ad10d68567c449921ad975687ddc44992ead90e085b1c555926ad8b2f8a90457a92aad8b168248c449a0c450ba28317c2ee20b1f152087c7c2b6a17a10ef08578410b22a2d1ee68276414fa1d7d047685e6419da16cf0bec8572411d20cb30fc98782c3b1631410ad64a8b62c5a09fd0afe829f4127a08ed174685b3c505b08c50bec8572411d20cb3055987e4c18a615b30fd982fa416313dcd8b16826742cd135cd956682a4c2e060bc30f658572c3f261e530bc987fcc759b34a504404ab363c4621a504218290c17460bcb0fe587e4c2ca61df30bc58fd3619aa2f4d8b8a856b26e9b1643104649d363ffe15a70bd38259c1ace0b67067385b9c3dce1de705c38219c3cce16670fb385d7475d21dbb06168b9d4449b0b4d0b784f13612461fff1b86831142d8e1e970fbb8787c2d3e159f06318359c171e17af0677878346b1a2d8d8bae82c7a6b1b398d15464963619a21d809cc6c7d04644a0a2d1574834ac7ac12e8d8b16832f42bfa1fed0ecc4aa362f423c8c9946c2534451b0b6115124f236512a092b0ec082e041ac2317506974c236109a0a2c9046c320c162a3d850ae14dc36124617ff0fff85b54621a1eff043187dfc6a1b28e10afd82fec738228a89886c5ffc3ffe3a0d047f8579c60ea2c949d06c58b412461fff18fa85eb418da0a63057f8ffd417cd280d8edd834ac13d624949ffac7834492a09eb0af5834ac2e561dbb0ebd827ec2df60bdd04fe8a5e45482157c98fac7ffc50ea15a70bd38259c16ce0ce70b7387b9c3bce0b8704338799c2cce1f670bae8bdd261eb16890b78483d63bc6084c9fbacd0842bf92f758f068b9d42de20b4d0616876ec1a56092b0bd08760417020ce105338c5d617b2172905128de925ceb09eb0695876ec145a2a410f468239c2b6a0b1504068320c666a24b4943ac9ed479a9307586448fc4240eb095311728354c14862c6893dac7d4419a22f1095dac788c3be60c4b1a528355411020a9505298254c45ca165306a98210c3f96084b05d1856b42e060ae305e4877b2596b1f510b784d2d63d5617fa925ac22042d2a34a51718877cc17e62f358fc98314c1a16088b159ac21d42ce933358f1185e4c14a622e50fc98594c108629358f6587f2c426b338505d14f8d62fb215c905b4832a4110229d50bc982cf43bda1f9306254d0d670a208b4921ac788c3fba0c3d0b5f82c542b6a17d5155087cd24fab168b06a9823ca57ab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabe907dc7ffc136a17b5055f878fc67762fba95bdcc5ec720217070443834ac11560c6b0f958f7ac1821317b8fff8f1ec78b60c1104b587aac2ff61efd04fe8faec3c7d3c7b983d8b6ec13fa09fb1c3dc34ac12563dea983dc25ec3d5616ab1ef54beee5fb60881054a85e4c464208d499ddcd2943be63cdb0ff94b6ee3ffe1e3f1f5d87bf43bf608ab0ad588faa7d77162d049e82fb411da1e1d1e1d8b86c4a760a650b3289cec2b5a088305e485c5417863f3b8ef68272c18a60a4a939dc762c2f161f930b2987b4c3fa608310fc88f4024a773d5b0fb482f24148215ad0ec585e2c3f2616530f6987f4c10620b891e804f0ee3ffe2fdb0ada82afc11c20caf05ec8f56c1792241097edc22042f2609530fc98354c3be6084b1fa64f76e3ffe16a90f94856b4195e1d8b04be87e4c157e1df311ad4db6e2fb215c91d2d823a419661eb31e6dc7e4c3ca60bd30ae98d7aa71b708c519ad4a36e14c20d58986dc7ffc2d4215a10be7823142fb215c91dac823a266b715c9064c48d6e2b6a34a49eadc23a419660ab30fc98314c3b160a4b0ad68220c2e2a1dec9b2dc2e043b01265b85e287e6274b717d90ae48a46a64b7173d06418d80a78b71fff063d825ec1a561eab063585aac182216a10ad085f3c3b0208c50bec8572417020d610657822042f2609530fc98354c196617b3042582da4193208a9059e856b26537162d0afe87ba4183a0d289a4dc57041101249b84918a55451371e7d0bb14c26e2bba178510f5827f42bfa1d810460827a41a361f1b069582aac18f61707068389342523708e906598846e3f263e1b8bc9822025c370cb30f5987e4c3ca6179305e98574c5bd53c1b8f11823142fb215c90474832cc15661f930629825cc17961773059c82e8c2e0616b891f5c350412413deb86a0876025bd708811af5cf4044bd71f911cf5c2e24106129eb86a185d8a63d70c210ec0487ae12561f2b0b55834ac11561eab0f038221c12f62f189e75cf1ac3d1a080905048f5ac18223cdd0635483ae3ea60c0b04d0858d26ed7162d04fe87bf411260bed05a1823b27ad71fff0f60858843c9e1e3f058a82034190620dd17988df14411a1f550eba859d264d709fb11ee8804278d724ab0695824ac137637a11dd5877ec2ff608ab0f5582bac12d634909dd5c7ffc3c7e3aab168c8daac2d620aeb0455859ac2bb62e8106088ac64181217e49b55c5fc45bd20c109d55c7ffc3d0a0bef0ec082e04101a34ab999a822024957162d049187ffc18d608eb0ff58286c3d361edb0bbd827ec2d0e2ecb0608882142d4215a10bf8830242f421e4f0be785ac4116208c50bec8572416ca1e8517448c6244bb20b2b0f9585aac10b2172b045587aac6daa179b054d825ec16d217e90594827643cfa0a7d0bb1823b452aa17ed045e87f8a5d971eb10f118248c3ffe1ec10b108de843c9e1e3f0f9585aac11561eab054d8221c12f6228b1c8585f946b160c250bb187d8c58da17cf046285f642b9208e9065982acc2d661eb30fc98314c2ca61e5305e9825cc19e61d8b05e585dcc3de615cb1e8082e8c1926096506848ce2c16720c830b5c4ce2e108616f90f6182aa45fa1358b8b168248c2daa17a30b898329413fa1efd0ff482fb4125209bd0ad08566245171e23049187ffc3f8a0bc50bb185f3c102617d90ae4823a419661eb30fc98794c179615cb05d182a4c2e06080d05e14e42e3d621e230fff823943d0a093105f785d7464fa1e090b50856842f9e08c50bec8572411d20cb305598db543f260c53042c828942e520bd3067982f2c3f6625d91e80832641612173d0b7c8210c17453ef38f118edcc4966083d056b8567c18fe3f131ca98de84127e092b0695876ec185a0a2d1520831343d1a17a1121a4edce12460c5d163982bc41a8a0b450acb8767c2ae23f131739858845b1a0b8e9739ce71412d222730bf287b6c64c615da9139c7a143f0a3c4c9639c248c6f660c8d05ab828b462260b850b2785d742c7d37b384918cacc7e2639530b108de8412561f2b0695822ac3b7609fb0ef5830b4145a28e104fe8bd4c16261e7113d04cace59c608b918e185d7418ad34b39b218248a4967365317e982c442e221f110478833c42dae0c8105b882a5c3d0a0cb1047582bac1a5608ab0bd58796c2e0e15db0bdd877ec185a0a2d1a198248c2ff217e504898b0ce2fc617629a19c248c3e260b250bb1857843bc616b50f7e4bf4e12463f1311a989b4c1a8a0b45067787a142fca1edb0aed834ac1156092b05758de84156236d38468876024da739530b108de8412561f2b0695822ac3b7609fb0ef5830b4145a28e114498bd4e2de22be30ac4823943d0a1f85124e48d4e12460c8d0ef7828b43d0a31129ca9c82145fba215298a9c282477c5215395f187a143f0a370c9b29c55e473260815060a828542f2e1e1f0baf87b7c7e2630930f608de842cbe092b0695876ec13f60c2d05168a904189a1e8d04af856d473423e809cc9cd98c59c63f130f3782dbc2f5e30930b108de8412561f2b0695822ac3b760c2d051689ff451271e711b6e4c24e410a2fdd143a4fc4e124616d50ac28c44c185a0a2d05468f84c2ae20c6313318276c2e561ebb04264c44e3b762b830bdd4f84e12462be314ce85714185a0a2d050482e3477c637a1049587cac1a5608ab0f6d827ec110e17e5147087c4c2ec53be395d88e62257c7280d0616828b46bc637a11c014d78e1246092b0f95834ac11561edb04fd877ac110e28e10b78823342b1217631e71c5f8c2fc92ce3849182c442e221f110478833c42dae0c970ac2832c411d60ceb0575834ac2e5608ab0b838596c2f760c2d05168d5f442c709230bf18278c2cf13663845c8918a4cc7092306a282d142fc932638695822ac12560aeb1ac14d18e49d216f09231c248c198631a3064682d5c3ae20a2d0edd82eec2f760d2b0b95822ac12560b6b05758de843b020b9114484c68e6c460b490ba48285c3eee0bf70f0787c3c5946208517ee8980a59471e230f60858846f421fb70f7b824ac3e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0bcc87d642fca251d0f4282fba5b3f179304a987e4c1aa61df304258867e19aa08d50b8a82a542b59269f8fff87d9413ca3901057e85c1c3e0e08870643834ac2e5608ab0555894743d36095b042d85a6c17de17990b9c87fa42eb20ad10efc4947e196609b30fc98354c2f26080b1d934b87e2fe236d30f984987e46ee302f0f3887bc45fde09e51c8085c1c110e0d2b045587cac6f4231891b444bfbe79d62a6f18378e7bc13f617fb069587aac1256096b1bd08a1ba73df162d049187ffc795e09fd0f7e824f417da1e3f0476878747fee17cf05e282af45ade37a10b98824ac3e560d2b04558286c3d361edb0bbd82a6c110e3cb70bf24b5be18220c6b0535834ac2e56092b044d8586c13361d8106b0824a467a12a6f863d825ec7d520d2b0f558208418d616ab1437cba2442f1306f94578aebc2ff628490f55878c412d6217895d7c58b412461fff1e578304418d60a6b069585cac2e0e099b1d2d85f3c6a4a26af8b1682a743afa08ed0ff68996a795f1fff186d856842f9e325b1b134a2be12461fff1bd085cc41a62092b0f95878fc1a5608ab0ff587b6c13f61687044388a2c2fca17130bb187d8c685e1e0916368c36c2f9e093d1b1387f8c120636029a17c7a3419060b150aba88372605f1fff104788d3c6f420821049582cac3e560cab0b55878fc1a56172b045582aac3d561e9b0fad827ec1236095b0b7d877ac15360887062d825ec2de239010b9c8c33c74b617ce9867c58b43ffe29790fb087fa4157e398f1b4782a7414d1234f8fff85b54622e0d2b0ed5831ac3d361f5b04fd8304472ee08ab0f958216c1ab6167b0b9c8943c611e15eb05f585fac2e560aab0f5585bec2d360a870ec08358411820b6105d087fa4157e398f1b47878fa731f162d0491883a42bfa2e8d055e8a4926d1f162d049187ffc153a08ed0abe894745d1a1e130b8982fbc11ca0bf89847cd85c68c5208f9bfb8c45c1a5609fb1cbb822ac3e56085b06ad859ec2e723e0f1287c279472023463054387aac2fd53e0f8b1687ffc13fa1efd05f6878fc11da099d0b4e8760416c21f41055f8947417de1e850ffc4ffde2fb215c91ead4dfde2c5a1fff1bd0824ac16561f2b065585aac3c7e0d2b0b95822ac15561eab04fd8256c3bd60887062d825ec2de239010b9c827f43dfa0bed0476826742d3a1f61064487a24157e0c05128e82fba56ef0bef0f4285f9246ef0b81139b8d1dc62ee35711cbbc77ac110e3e1698bbc7ffc6f421f2b0f1f822ac3bd616f10fff8b59c52f20caf163bc2f6468d13477849187ffc3ce21ef10f1f8b2dc6f42092b0f95834ac11561feb050d87a6c3db6177b04fd82a6c110e39011e7587bf42e620d31049e8c36c45161e090bf28778c796f358b0bb14b2de75d20c6b04fd8304461b61d81049e87cac3dfa08ab1b1449cde2c5a1fff0ade8955c3de23ea916eb8d89c7ace30070be7832bc2b420bc5053e825f411da0abf065e8e0dc5e0e15ad0ec587e4c3be627269c1bc58b43ffe177d0ff6878fc4cb6251d04cd82fbc2e561e8505928276c2fc92dd78f58858b43ffe0cb304d987e4c1aa60bd305398762c101616711bab823b419da15ad0b548bd5c157e097d065782f643c4a1fa106ac4bd5e46b623b89babc7ffc14fa0c7d065782afc17b21f290630878941ab125578fff8839c19660ab304d987e4c18a60d5305e9856cc14e61d8b04a582f2c3f66080b1d0b85f3c118a17d90ae48e65c2cf6097b045587aac3bd608870b5585bc4720237a11b0b893a2732f1eb10b1687ffc612e15ad067682cf411da0b19064c831f417d21ea1055f87ca418c20d590f12859c2612f1e1d0b548dc5c602e37a09b8bc788c622e0d2b0635830442f4216a11b6a832641ab2173d049282e8a622f09eb0b838f85e68c639011b0bc7e143d0a310c9d0bc58b410323ea90ef488b9c11da0ced0ad685aa43b0230178fff82cac3e560cab0b95822ac1556091b04ad877ac18b616f10b9c878fc2b2a235b064e82afc17060a4304be82fbc14d21e850b9282fe245cf1fff053e831f4195e0abf05ec87ca418c21e589073c7ffc4ace3ea91803856b43b161f930ef98fc9c7acf0bd91bd44b59e3ffe1f611b934959e3ffe32fb0b54832bc3cfa097d055f878fc3b2a29fb0fc98252c17960c9d0ec08788c12461f2b04558221c2ec61f6317d3c5e0c174537a78fff85744630e3a270662832442f120c310f698274c2ba61f9306298794c2f2609730ec585dcc3d661ff31b1385f3c764e2d27044082e047d5230070ad68cbec7e4f0caf04be8dc9e157e272791ad878fa764f1fff04da85ed4157e3acd0f1f4b49e11020b811f548fb1c2b5a0bc90bb482ae419520b389b13c5f642b9208e89d13c7ffc6db620fb170d85f3c7f0e3247166382e047f8e15ad1f548fb1a7f8f0bc9047485da414ca0ba506548290410621ed304e987e4c18a609730bb982ce42d0616b89f63c58b43c3a08ed065e8eba413f61efd1c808d5c4110d2cc78b168f91c2b5a1e1d04408294c2ca61fd31e80824242de209eb0ef585fac1a5608ab0f55827ec2cf60a8704768e404197a1efc9f23c2f2411d21665044182f0c548f211b0f654c91e3ffe27870ad682f24600e08e90b3d82f641156358706574fe1e3d62178b18438f3ea4f0f1fff197d832bc12fa0abf1cc38a01c3c7d35878ef58961e2ec216f09cc3c7ffc73f61e3e98c3c7ffc3de20c491b6d85f3c2b4220fb15bd897ec4c0e1e3e9e43c5a4418612c878fc98314c12e61773059c82ae2610f273b0b2982e2442712f078b1687ffc3c3a16a9197d823b42ed20caf065e827244cb61e9b04cd834ac2e5617070afd8e404493526078fff8cfec5c3630071eed87da417b20caf04be82afc500f15b519dd4c01e2c5a1fff067682f2411da08e9053e82f64195d33fb8b168d3ec73f608ed0676890424bf7307b1e2d4e7ee423629fb8fff832cc3be632fb0657825f4157e15b5157dc2a5411a932fb85ec822a43ed13cfb9de08212a59f7095304404d3ee3ffe1e1d063e8bf6c2b6a) (ReplayFast.packedGroup 6 0x4ea10efd5fc463b020c750660877d29e2308b93c888f3443dba0c7b0b3d825ec1a5608ab0f558286c1a361edb0ef585aac2fca31eb328882f14e00165118694914464d020ae8bc88c5c143ffe53e10f5b85884902254c1230885f943db615db0695822ac125666118b8d8bbc28c23162d3e08857a413d20c1d1b40834ac3eb609fb29905f0461a360b1b0f8d834ac2e560aab04958236c2dd608250ff888e42902373e10614832f42bd20d1b058d85c6c1a56172b04558226c13361dfb0b7e879f43fd20be105cc5cf86ef42162ca9f0c58b43ffe7b610f608c7ac5b3e092b0595832ac2d560d2b0b9582aac3d560d1b0fad87b6c13f6095b062d825ec2fca17393e7098b8411da087d0b7e85a642dd23a8105f790a84ed4162e18614832f4ed817ce18f5887ffca9820825067687bc4b4c25dc105f7856b411020a95046a877cc2e861f9305fc85fe416a60bd3059485e44128208610b385ed863ffe6fa106769fe84b4c20bef26b0925842fca1edb15048576a9ac31e7d0ed4827a41a360d2b044d82e6c2fd209d8a4b0c7ffc195e726104f487ea43b02092b0595834ac2e561f5b0fd582094f4c31e710af056986854220751a4d9da82e4c31fff068d82c6c1a56172b0bd587e6c3cb608db0b9c820943ce21ef10af0823043e821df905f7881d4693644a0bfd0c30a4197a55c0b7d0c58b4a98277a1af5085f94178a7da1043e823b418f6097b069587aac1a3616ab17785f6862c5a51a10af48346c1a5609eb063d8561c2de208ed04c482d0c112571a1864a8f822a3436cc10b4c834ac13f616fcaf50c7b6c2bb64ea1869590b02ed431eb116cf9f6041102169505288235410621df305c487e4c444942a18f1187b4c3ba61f9306a98762c17961dcb3e40512867f0e15ad044082a543b7a1ea9052182354193a1df30fc98252ade43162d3290834ac1a361f5b0f6d827ec2bd209e90bf283074a64308250b7e879c43cfa5d2184609b4863b0215e1059585cac3f5565218b16824ac2f561f9b0f2d85ce498420c1d0ec0908842dfa76210bf29f0842bb57621b61082c6c3e36172b05558236c2dd608250f3887bc43fe277c0a110c77ecf84308ab0b8d9b086118209e8a610c7ffcbc8215e90bf282c6c3e36172b05558236c2dd608250f7887fc43b0208c10fa0877e4e78177c1849187ffc3cfa1e130af0823043e82080539e0c7cc417de1eb70b02894c4bb83084b1fc38354c12a6349aaae0c57a41a360b1b0b8d834ac2e5608ab04958226c13361dfb0b7e879f43fd24d0105cc5db06102231eb049587cac1a5608ab0f4d827ec15365a0105cc58b062e56091aa160c22ac2e36634104f45b3062d3216fd31a08ab12a9834d4128608c7ac2bd209e93860834acc68170c1850d834a2a183162d0b6a9e90281831e230ec585e2c3f261653069985ecc3fa61db30fe585f247a020ba30f5085cf4b08163418b16824ac18f61d810634823b29a83162d0b6a8346c1636171b069585cac11560c7b0fbd877ec8481614184e2820a42fca5e418f6d8576c1a5608ab049585c6c63d615e8bd20c24ac2d560d2b0f5585dec13f6097b2120c26f411da087d0b7e5b1063b16084b0fc98354c3be6095313bf82d52b0830c99044c8776417d17041856087602a0831e23190885e4c14a61f930b298a4d29f0317d90ee4823a2af031d8b26c087e4c3da57b818fff825bc160a4680a5c0c7ac417827d810b388214473d57d818bc4820c4db030a510440536067f0e17890648830c2cb03162d049585aac1a561eab0f03825eca80151818bc98294c12a61f930b298354c3d961fcb04259f202cd033dff0b7851a063ffe237f04b756a063be61ff30fc98794c3b160bcb0ae59f206a9020ba2ae40c5f6411d21f690ee48a752a9030a930ee182f0c14863950ac40c58b42daa0c3b0b1d831ec15aa1eb50bca823b2be0337a10ac28304449d232e90b3585bc411560991057585ac2960309a1051a5cc0611561deaa980c248c154a1f130b788b07418596d018ada82e529a0309eb3b005d40613d615871dbf85bc28a03179305a9822042d2a3e50a480c7f2ce20316530529544062ffe17930f058232c11021fbd0b4a822d2ec0315a13800558062b3615db0bcc9d0042fc95a018b7e879f43fd14a018b58823ac15d60d2b04558226c2bb66c018ff487d642fc97401865287fa2a80308ed04a18288a880315f504b0889a2b0030d2b063d5a0062da21d80a400c27ace00326710b785400611561deb165a500063d36099b069585cac12560ceb16ff4affe115633ff844385d8a47ff0b910b584f7fe16a21d8096ffcde842d6135ff85ec85ca43ed139ff846285f642b92362714168db5413660bd506a98e3fc101615ad054a8fa0259ff258d05584d3fe148615ac927fc7d44156138ff8ec58212c3f260d530ef98254c7d02277f8b4a8220276ff0acd04494adfe2c1a1eb699bfc32942ec5237f8fff8de9c3d6e1649130f826d42f6a0abf0f1f8947c6c4e17cf16cf8ec9c3be60bf30ff987e4c18a61e5305e98782c3b160bcb05258572c5c7e2c77065782f84677d2bbf9b3885bc2677f22bf16df82b944d3d2dbf985f85f143c4609230bb085bc42fd61eab054385d8c10260ba3155fc2a4c2e060bc2915fc961c3bd617eb045587aac2cf60a871f2f4c2fe3ffe233f0f4d834ac13d616f10bb0832bc667f3d67044048cfe3ffe1f9904e4823a417b20caf1f1f834ac13d625869f1fc7b6c4f3d2e3f8f5887bc42b420bc50b3887ffc4d3e29df1f6f856f416fa30070ad68cbec152a0caf0f3e8788c124617a1046c822d42f32164d0f4d82e8c1a561f631da04a77e12f61eab0b558de7a7dbf1fff15af827ec2bf60bfb069585cac1556089b0b838266c3bb63e5f0fcc85e6413921fe90bb487d6411020ca915bb4ad7e40be3e5f0b7e8d57c1a56215e9aafc58b414361e9b0fcc87fb41251215f84958de7a7cbf162d0f118248c127a0cbd055e823b42ec61e1d0409856b417460bc90b8a82a0c3bd9205f8443822ac3e56379f9b2d822024f3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162d049185ffc2daa0cc33554834ac3fd61edb0ebd85dec88521ddd0b5e87af417c21e1d0b4e85e8c17c61de3041485f942ede1e892ad485bc452f215eb0ef59b4842e5608ab0fa08256c15b6085b25e885a92ab531e09044882c54190615752754877b42b5a51a98ec587e2c3f261e530f8585c2cb5514ea986258792c3f261e53068582a2cb55308750f3a5aaa62c5a17ff0495827ac3cb60cdb049d87cec18f608ed0f0e85a743d3a712905f09bca42ede17053e14876dc3c1a0c750ec087d0413e96f298bff85b5410521ebd0ec087dec19f60b810fa08358412c2172b055585bc419d609db060d85714d4a217e50edb83214eca21f250ffc932c4816171298bff85b54410a1db706429f0a410521ebd0ec087dec170209610b958a91c79f616f10535856b41822171528d85f0a62ffe176f380087bc4d311742985da82d8475d244298b6a831ac2ef64fc90608520a62ffe080d059f540a62daa39010ac985c1c2d7a0d2b0bbd53f263d321ebcbbe4dcc241a56092b04f58226c3f361e5b066d830ec2c760c7b0b838e404e89275c90bd09e722eb9317ff0fff87dfc79a208febce4c58b42ffe444904148760417020b6106b08258486921dff045387b5c161e0b9f0bcf8577c2cfe16ff0f7f830bc2de208ed0ae28787415ba0b3f040685ffcf1921db72264c3214969178c993d49a94413220be1067582bac2e5608ab040d8596c100e15db0f0485f944f420b8d3da4c7c942b066b498f9c859e296932a471e7d856b42e2a7eb0a1a4c58b412463cd10fda85f743c7a0b6305938335c3c1e099f0f6f821fc2bfe0d3f0b5787afc105e1efd1042856d417f620110adb82aac190a160d15238f3ec3f76082d062682c5498925c49854a876f468694c49bf58856b2e89317ff053f8f3443cfd44498b1685ffc2daa48891e68823b43bfe08a70f6b82c3c173e179f0aef859fc3cfe16ff0bb787874153a169d0f4e85ce415aa0b3f0b8282034e0021e710f7885ffcf5121db734c4826fc176a43b0b4c4c788c2b6a73d115238f3ec2b5a088305e18324c15260ba30fe58594c14a60880bd44c9ea417c26a51067582bac2e5608ab0b0d8576cf1120d650ec0834a44a120d612b0085a92f1137d710bf2562262ca61fcab444c2d34185948898b168248c2ffe1e3d06b182d8c3dfe1fb50f7e857ec2ff6172b0f558586c12d60c113b00834a2e61317ff0fff876ac18d608eb0ff58286c3d361edb055d876ec3af609fb0b43904243dfe1f7f05c987ed451c141098bff87ffca1e217710fb8824243ce2520937f8823fcb4133cd13504c25ec3d5672098b55899c2a413162d0491899c416561f2b0b5587a241312172b045587aac3b0e088704bd8e40411da17e5054e85a743b8a08930bb15bfc62ffe7ef105fa97bc43e8a48f10608826d43f6a08a70f6b82c3c173e15df0b3f85dbc167e4df18bff85c143c1a1db7058a85a44190637090adc8d26c2ee62bd1066a507c6e3427f30bf78d5bc4bde34ef10f4485f929de339013b78ce8a4110d56f18b168248c15ca0d6504b0826243f9a17e30ec082cac3e5616ab0b95822ac3d561d870443825ec2ec608ed054e85a74112548f18b6a82a64174150f18bff87ffc84a21dff045387b5c161e0b9f0bcf8577c2cfe1e7f0b7f823fccba21ef1059f82034bae1437184c885ac2fae30bc50694575c62c5a17ff0661877743c3a0a9d0b4e87a74dce217050682832142ede1fef0edb82644bce30ad10f985b9c62ffe54710edb8c8a4176a1e0d0b5882ac42fe21ff104c8834a46b061f410bcc87cacda4208ab0fac89ec2a8e317ff0b6a85744ff6209b50ada826fc16c21d8105959aec43e557fb18bff85b54fb620b8139e887604137e0b2b0f9582ed4d763172b0455878ec14760ad521d8c25343d697db195238f3ec2b5a171528d883044176a4631041485714b26248313b5885f92a36317ff0ad0830bcfd6333850f818788c41e2293cbb58c248c182246312b989dcc43e4a4cb10f04821e43b721fe30ffc85d8c12b6172b0f83532c6179a09cd13d0857d411560cbabc58c2cac3e56172b04558256c4f421ff92058c76e43c117f3197988a3a4110217151c085dcc6fa627650ab98c248c1ac20ca50ec087cac1156088713d085d8c3c1208790ff15f4c615b616db0b95822ac1a760cbb17348573418ea09f4ac98c7d043b020b2b0f9585cac11561fab0fb585e6c153615e104e885fa4164a09d8a318c34a4178a17992c1887d043b020b2b065585cac15561fab0fb58256c18b615e104e885ce43eb20bf8ac18d7f442fca48319c80877342f9a1f070b95822ec2be95fd18fac87fa419360a9b0b95822ac12b60adb042d9d94497a317390ffc5cf462d2a15c1046a877cc3fe61f930f2982f4c2ba625eb14b0597462c5a17ff0b78857ac3bd60beb0bf585cac11560aab0f558256c15b608bb0ec387cac10b6167b0b4d82a1c11da3901054e85a743d3a0b3f25289a9443b6e0c85206887602a9a37891384891346108638a4bc68c788c1102629105299c346108616533068c7f2c174540d1849182e0452f21f410ff494544182275512ea883594eca21f250ffc85d8c17721fe305e6827342be95d51849185f943b8a4950baa8c248c2e720d290ffc85e64eca217c524a8c5d8c1a9a0892a8a8c5b5417420829054c85ce42fca1ff93b28c788c2ffe16a50ff78204ca3020880b528c78346b054a518bff82fd42c1a2cff0edb5094612461fff0aee8337479a20a7b0b3d825ec2e5608ab0f55822ec2b7616fb0ef582a6c110e16ab1c808998cb72216f1064682a342f7e1fb5041656e463ae2539105e29b004a12153918fff90a44182217b50fda85dfc19fe1e270bab8303c153e0cdf05df878fc101a1fff2f4887adc1a527e9184c888e42bd2315d106428760417020cc10fa0834a42b8a17e5158c98a441706090d0afa58a4645ca0880a148c30243b0217e522488248c2e262e8106b0855f289230be10f7e5e24611aa0d551a4d85c5440e97091ad408788aa12315a10bcc5824613f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff90f9285ce44f4217630f0485ee43fc57b458bff87fbc1a0a7650a5a2ce4043b26170706959a912868b0cc30b1685ffcd48a0d2b0495827ac18f616f1047687bc43c3a099d057485c6c3e3608ab05558576c2dd617e50ae287fc44722176f0edb85c14d3116a458b168346c3af60ae904ce87772848b162d3504823b4133a0ae91cd48346aa88b09230bb18cf04112578458b168248c2ffe16d51042986e43b6e1eaf235c826fcbb0a1e71331c823b418f6167b0695822ac3db616bb0edd8221c72021e8904c49b9e2bb0b162d0bff91c14a07208ed0ada832143c3a099d05748346c2e360d2b0455827ac19b617070b358576c2de23901060887bc4181215a10b5085e84e7a217e506179d9443bb215793e825b216f60a4c85bb8295212e90b7ab904fd5521679a246b92382512163c460bc30f658272c3f260c5305e5858ac2dc60ba2bf82c2a4c5f095f058fff85efc3f6a79b8bb82c7ffc3efe1fb5263c51c16ed724bd8bd82c5dc43ee21e7134829a824eb915305849185b5417c609bcbe82ca91c79f608810ad685e4c2e2a09ed0fc982f0c2b4a7398b482c7ed4172609230b6a9981410c6350cbf02c32545e6241f1046a8310c45ca349ab302c248c2daa3cd1063d834ac3d12720584c4948163db616bb0edd9b9e2f80b37d10b1a85a54d9314c058ad685f243b161f93069951016164e7004bc02c5ffcfff20b2704539c01679a2097b30dc91ae48cf17ff9a41c9f9e4136a40392bfc5dfe6109a1fccabfcc58b42ffe74493ae482ed43f6a1dff0f6b82c3c173e179f0aef859fc2dfe1eff04df823b43c3a0a9d0b4e8267415d20d1b058d85c6c1a56172b0455824ac2f5609eb044d85c1c2b0e099b0aed85eec72026f79184087fa43d5e67790b7882f842bc20b81344c9a3e43e8a0bc5061787764193168f98bff85664185e1dd9064c8769496917f798f0682ac2bef31f030ef65bde62d426779184087fa49af16779849185ffc12121e8904c485f9411261f450bb1877142fc6176f26f887f329af317ff0b788578417026979061782f142b316979844085e4c5b3e1f930ba9913242f817e79a73c8330c84f16e7995b485f929cf375c904bd9dae4411246798f559c82497b15a798fc98314c2f260bf3293ccd26c494a0880a13cc5ffcef7248790f7f931e6172628e104fd877ec1a5608ab049585c6c8a2148798b1685ffc8d7261b9219c823b479a21e1d0b3f90ae2ef73162d063d859ec12f676b90695822ac3d560d1b0ebd827ec110e16ab05748e404133a1ddd17408a38486724bd8bcdcc5ffc3cfe744905c9831ec4c4a7bd8b0dcc58b4ed7208ed04ce82ba471020d1abb5cc25ec3d5616ab184051ae6d5727ab9869596ae612562e80b55cc58b41a360ae904ce8822411d942b98b1685ffc97b2744904768f344133a1dff0f6b82c3c173e179f0aef85bfc137e0ae91042856d41a36171b0edb834ac11560c8504f5859ac2de20c110f7885684e7a24b49061750ce62c5a09230bb887dc4cc7208ed063d859ec1a5608ab0f6d876ec110e39010f449a0e2c273349b046a504e63ffe1e0b04c58252c116a0c9d062187932cc73162d049182a742d3a099d05748346c2e360d2b045585c1c2b0e15db0bdd8e4043d1209890bf2820b411262c32b41cc2624afb14839869f900e4a07317ff1e6882cfa80730c7b04bd834ac3d560d1b0b5591442afb317e5041685f8c7ac17bd9849183234151a082ca5ecc31ec14f60d2b0b958346c3f560ae936ecc23042bc14dd98bff87ed4167d55d98b168788c12461fff0b6a8272419d277c90b1e824f492d20cfd1e688be2411fa0c7b053d879ec12f60c11069585cac15561eab0b5087a642f421dab04758286c14b61edb0edd85dec15b608bb0b9d85aac3b020d2905d08998c137a0b81066082d8412c21f4106b085714fd221d710f7885fc4141217a30fb187b8c2fca16a50b3c830942af209f9370c97c64cf321e3f0b2f8347c10ae0a3f0b9f87f1c116e15cf061f85cbc7c2232c1064287764189a0bf50aba911643b7a4ee9262c87e4c17961e2b05d18324c2c254c598bd987b2c19321fa50ee1511667c361f930bd987b2c19321fa50ee182f0c3e0615ad05c58314c116616730b65983a2cf331fff33f492e6417ea0a2d15bf52e66b6326998b9ccc77cc18160d550440820d410a6093506299d6661166167304d4835628b330a950ede895541aa969998fff97a642b7e08bf0b8f82afce1324318af4cc788c2b6a4c99394c9226417fa17fd0aeb82edc548e0c850ae15ca663d621e230586822343cae0c35364cc846c18154c998f588788c148a09450b4b82b3c11326899908d85eca91335099218c5c26681323e10a84cc31d43bea40998626855d4c0315f198f11820f4147a1fcf05578776412b22c910b8c56c663ffe0cdf04af8f8442b6a0c4d3d0c50c663ffe6d19328c82afada3315b50fff964642eae65199f08831342aea5218ac8cc7ffcfc320c850f5b8f844189a157535745f866f1d241f123b45b8662e921f490b3b831dc3bb233590b8c5e866102a0c15050a8355466420b34a90cc7ac49bd216110f0885f9c2e2e0d17064282c543bb279690ec587e4c3da617b30be885e94193160198b96822b4195a4de9052b85c5c162a15b52e2459fa63d6208a106508209c2e8e08c7058a856d43bb208350b8c977a62c160d530639537a6d5d278e920f4856d4152a62910f1182c742f0608b505d18c374121541e98ee787cbc3bb262912774c788c3e3a0b1d0bc183564174630dd0b395aba63d620865063287694190a0a37064c85ecc3f260ad305e9878cc12a208890b385e3a6c5222a471e7d856b42e2a1f032fb4583a613520d5905de8790abed31ded05e18312c19261f9305658790a8ed31637051b82c543bb279690ec582e2c3f260c530ef98302c1166167306aa820d41352093506ac5e5a62b5a4c490f818fcea92d317ff0fff877fc114e1ed7058782e7c2f3e15df0b3f879fc2dfe08ff281482cfc2ffe48293a14909a4137d62698f4485bc284d3) (ReplayFast.packedGroup 6 0x15cb1a4d859c4f5ea17890f33830c42e4a0c910ef8857c413e216673e0285c542f9258410633827142fca1edb0aed834ac1156092b063d85c6c7e895bf5b57a877cc3fe61f930f298762c2b960b4d0f0687d44fef208eb0575834ac115617070aed85eec3f9a7af50f3385c94edea15d914d8820e468d20a66bb7ac248cd32a17e50ba18b0caf5eb70912a4091342d5eb162d31ba8b6c410ce0b4d0fa89fde411d616eb069582aac1256093b0f9d831ec15f61f1b1e68827a42bd257750476830743b0256e505d485b04f0c957758b16821743f3a2e68bdbac7e4c1a155b7585a6878343ea20ab11084830b2c6eb1eb104b48d2941102179305298254c45ca1f930b298354c170617b30f6587f4c3b66084b231a859c43cce17250ba89fde411d669950695820e414721e1b0f2d824ec3e760c67040285b143d4258410ee4856b43c3a0a690b6082d345cd158758fda824e4a06a24e93f9a986d4e36a34a52992822042f260853117287e4c18a61ecb04858562c2d9646350aba85d842c6e55b50ad68790c192675b58f8182f0aab6b1fff054a876f42f060d550f2685e84568171b58bb08b1dc2c6d61b58f589f81417822d9f1d66877cc17e61ff3040587e4c18a61e5306a982b4c17a60b3305058574c1366167125c085e2410620c3106a8832443be209f10520858d43ed217690b8a902d62fb21fc8bf9ac7ac4186e7e053e9a877cc3fe61f930f2985e4c17a615d31a4d9ccd62ce217890548830c2866b09c50bf25f4d63d625325293c85e4c10a60a5316cf88b943f260c530b29857043da60c0b0f6585b4c1216158b0fe9859c42f127a350ac7918d6a9026654bd1ac7ac43ffe157906a885f443be209f10b1a85c5418aa15ad0bd082c742f061e4d15a0510d6124617630ba1951145cd2087d042a540d6124616d504b48be244d8a0c110f44826242fca5cd50695831ec52120b1b0b8d85cac11561ebb0bdd8ada2fbab1da5044285c141a0a0c8516d8953543ec64555049185b543f6a3ca9049b830dc2e4a26a917c489b142ec60c110bf282334b9aa7ad58695831ec52120b1b0b8d85cac11561ebb0bdd8bca2b9ab1dab1404923c43dba77c4aa6ac788c124645550fda8f2a4126e0c370f1b85c944d522f890608825842d4226c50bf287714138a1763051b8204c17460bcb041587e4c3ca617b305d99610413922ae906958a0243dba6c84a2aac799c10ce0ba70ba89fde4e2ab08eb0b75834ac1556092b063d87c6c7e894e55849e87a24b4a95655ab4a88692ccab1e2305299c34445c95a558b1695c948f2a15d914d8820e4110a4c9505339c054434a0b832b4a8799ccf2a0ba73fbc823ac1a561e5b0fed824ec3e76080505a68b9a410ba0cc1042a55e565b3e4724b3cacd1a4cc2947958f1197c5410ce0885380a93254434a0b832b4a8799cd32a7f79358a82e9c167a66150ef987e4ca64a65e4b4cac23ac15d60d2b045585eac3f361e5b0b838561c2bb66a950bf255a563c460843156682e8c92023210b54ac248c100a17f90b9c87714118217632a22879f43dc14c958f11834f419c60a9305e187b2c2b961f930f2985e4c3b161ff319088abec2b595f15b3f282064d82a6b150682832143cce0ba70ba89fde2d62b1e23380a9fde4174e7915067182a4c178615cb15238794c2d2a15c10ff982352f22b1e230bff998543be60bf30ff987e4c18a61e5305e587d2c2b960ba32e0a87cf2cc2b5a150b4a8570411a95a158f118a91c11020a530b2987f2cf3ca0ba32e0ac5bb462796c15847585bac1a560aab063d87c6c79a215e904f4830a4c68170158fa882e9c3da21e673ff2d3f94bfcb54d10b4a9e3429fcb1e230691834f4b4c167e5863385cf4167a69a534729139485ca56e536f2993943da26ee50f335b796fdca78e4a6f2c77cc3f261d8b32f2c2f2c8bcb2fa70ad65e7963c4608811e7d98a4414a615ad0b2985e0cc1a17ee5bfbc82e9cddcb54d12772c2a542d2a2410ab72c23ac15d60d2b0455831ec3bf63cd10b7e5cb96192a2f31058a8355285cb1f7d06708760412560d2b068d85b6413d164e58fa882e9a89cb0d053c72c799c19c22f44b472dd9943dba3cd10fbe831ec14f6167b04bd834ac2e5608ab0f55823ac14360d1b0f6d8761c110e16ab0bf2965942e0a0d0506428599c3cce0ba70ba887cc475021fb90574565963b020b8105a68248c11820ae90694877142ec6089305c198a42eccb5065069585eac12761f3b057d8322413121ee106608230413d2171b0455877ecf0ca16fcba32c58b412461e130ace855f2f0cb162d3832855f42b3a2e68b832de494124550658b168346c3eb61edb04fd857a413d217e50b7e82e74d74a1e67068297692d74b09231d4087ea414521d8104129669416555da58f339969417023cfb1a7f98a42cb4b1d810f3498b04165559a58bd18f142d34b6ca52752834ac12560c7b1e68857f43bf66ea58455998429d4b09230b6a85aec3b7609fb0f7e857f479a20cdd053d85cac2df6157d0bd1823345e516ca584c483384f14a3cd10afe9129675d209fabc52c248c18f6167b0695822ac3db61dbb04fd8221c2fca082d0f7e85f8c513557258fda824e4b64947259a348eb32f64b39a904fd56c96124616d514d4834ace40953258ec58212c3f260d530ef98254c110234a50b4a984e4186d452592c485f92f24b1e131734564962ffe1fff0eff8229c3dae0b0f05cf85e7c2bbe167f0f3f87bfc11fe46b904df92894198639a9352252896f84a4b4521a28359419865c24be12d1c14a0715c258b1685ffc2b6a6a4528e2834ac410a61b92382827ac3b6e08ed0b78832143c3a1ef1215c9cf443dda2410bbe2c5ffc3ffe780505a49b2143bfe08a70f6b82e7c2f3e15df0b3f879fc2dfe1eff047f9e114176a4dd904df90914968a434506b28330ca38b162d049185b54d48a0d2b049585eac13d6089b0fcd8796c19b60c7b0b8385bc411da169d04ce82ba41636171b0b95822ac1036099b0fbd87a1c61021fe90af082f8417021f410acc87af4f68a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba70b338799caa7a082d0f4699174ae7b1eb13bae8590c3ca2349b2e9e9cd34106216710f3290cf617a636590ee1574f63ba642a106a98772c64a1553d8edd9e7743f75453d8bff9ae74ddba0ce70af38239c17261f4d0eda938f4b6ea0c8505d3538f6dbba15d916d8820e414720a670633990f4947b0d2b1e225c8f62f2609530fc98354c1966084b197d93e042b59743d8bb1859f4a889643d8edd820b43d1a703d3eee8e1146421703dadba82e9c17820b15106e87c0c68d21f5529ee87e4c19663d67197d82204172a085339eec314c2be553dd8bc98762c73aa0880beeec2c5468d25b5cb6eec7a24c3b94ddd8fca87602ebbb162d04fe87bf417da5304bceec34ac15560c7b0b8382fec798951dd9e928221ac3bb09230b6a8f114bdbb0d2b29025bb76bf3a7b9d05c987ed4127224e905a687d84196e08bf27ae8313c4d5226c53e6ec7a242fca44dd346e834ac3b76635d0416513762daa1dc53d6a9b972d1bb0c7b14848f3441636171b0b95822ac11b61dfb107453d7617826b5cbbaec5e4c5ab2675d8fc982a4c2e062f84adaecc61496b96b5d858a9757296bb2359197d93e044821635d849187b6c79c63d60aeaec5d843e5e585d04f785c9412c27c5d0608989748cba0a6f064185a4441ba370904c68d80c667d6e5d8f6d876ec2fca082d0ee28f5828cbb16d50ec0824ac1a561dab0f6d90cd41741625d97988e11475097c5d8491879ac66d20aab0eed87eec8a49645d858a91176190620dcbc2ec2f04b0bb35ff342ec32cc3d661f930f2985e4c17a615d325c057e76110a0c8516d89ee743f6a3ca90fb0832daf73b17ff2dcec7d84137d6b9d8bff878d42b6a6ecd0b3f8579cc93a1de51c8085c1c3e0e0887069585cac115608eb068d8246c11761f2b059d92a742c5a17ff2a4e876dccd9a0b4f3fb682d343fda0ae91a0493272953b17ff2a4e876dccd9a0b4f1604827a4169a4c9db400938b2e93b0b15368e552763c1a24feb24ec5ffce7da751d35f685ffc3c1a1db733669f8145b620b4f058a97fb42ede6d1d0ff78a6a41a560d1b2d8ec57a413d20a291d405cc762e0e08870695822ac1a361f2b16045b4763c463335390e5d4762ffe0b4d2df696474cd9a4becac8ec58b43c4617ff16d882d3cfeda1dad067687fb43c1a1db73f0282c54bfda176f3e0e85c943fde2075390ecd26cb15a0cd506919c242f83b0c89280e8e6a412460d1b0574825842ec276f10bb187604cb4a17432e96540763b8a29a9200ec5f941a561edaaff6c320c2d2220dd1b8485634693629611f1c83352b7db17ff35f6c321497db1e0d0edb5cfb6975a0b4d2ef658fb62c5a17ed05f687f8abbdb09230bff9aeb482da0d65045282a24154a17250f5787fbce1da0b4f33668781417b217290edb82ac4af2a08eb067582bac64220d2b0b95822ac2f261f9b0b838596c2f761f930f9c85d8c3f9a0cb304f182da413920b15053c89de42edd70ed84b49fdb413ba0d0537b65fdb6abb259253be25bdb61246676d0bb187d8ccd59676d8bff85c1c3e0e0887069585cac115608eb068d8246c11761607059d82ac43b6e7fe53cb695764ef89796d8b16876b43fda08c305748b9a42d821e68a0b6c58b4124617ff23d6876dccd9a0b4f06448a6a41a560d1b0f6d876ec2fca1fcd0bf1825842ec22671059587cac2d56172b045587aac1236083b045d8221c12f644010bb185a742e8608ed0f3487fb415d177adac568348ce1225278a3d6c7d44156239a904755aeb62ffe63aca5d6c5ffccc5a6dad31d6cb6c4cd9a1db70ff096dd2db5b0b4d049185ffcd15a17a30fb199ab4ad5a08ab0f9582bac2e3624ff0edb99b34190a0b4f160497f943fdd56adac668248acd5b162d0bff82a242e4a1fef068299954b15a1db70558823ac1a56093b0f9d8281c18ea16f50f7a85e74118558ad93bf95342d15b162d049185ffc53520d2b04758346c49fe1db7336682d3c13d20c8904b085d843b021f2b2e96822ac3f3a088732d285d0c2ec55d2d8595832ac2e560aab041d822ec2e762e692bba82152d25b0c9517988a344564a17152096c254c45ca0d5306218b1a29c5b09610bb095dd43cd1662d8bff95f343b6e66cd16d882d3c13121e893e168e6a43c0d7c2d8b6a8288c2c4667cd3016834ac18f6474d058d85c6c2e5608ab0f5d85eeceff1602d8b168346c2bd2474d050e98334cb022670abe6c2d34a79967cd84918278c2bc61fcd0bf292f3610f61eab05ed54f369d9a092305118588c939a09e30f4187f34177617bb0b95822ac16d60aeb11ff52736124641cd069585c1c53d541cd8b6a85aec3b7677f8b766c2e4ccc994ecd858387aac3dd624feb366c7ac417821f0516cf8eb343be60bf30ff98202c3f260c530f298354c17a60b3305058574c1366534d0b38563362bb617bb0bf285f8c3f9950cd855582feac19b0923063d859ec1a5608ab0f6d8221c2fca15e30bb151d362c5a15e904f487e74143a08ecb9a6c2414fb01534d8bc4820c418620c910ef8827c411020a4132a6555362ca20880b2a6c7da42ed217d90fe485c543dda1634b8a6c31ac2cd6096b0695822ac3d560c7b0b838241c2ff62f18b326c7ac43c464e8d058685c34111a15b1067387ed4127224e9055b832149b1a1df305f987fcc10161f9306298794c1aa6179305e98782c3b160a0b0ae9826cc6936638d17c48293c11027b8d8b4a82cd4d71b08410fc087da414ca0830b1c6c30442f4216a1059a8bd043fa94d8da93c85e4c10a62d9f0fc98314c17820c0b04858293c5f120c110bd085a84166a0c550fea53a363d624e553eea961d4b7ea0ba73f02986d45b6208673f06949e42f26085305298254c5b3e22e50fc98314c2ca60d530ae087b4c1a6617b30f6585b4c3fa61db30425859c48c6a17890f33835442e4a17d10448832443be215f104f88599cf80a17150ad685f24f3ca17832c2082a4c890a0c670481820a4138a09790bf28596c2e5609dabf06c7ac43be60bf30ff987e4c18a61e530bc982f4c2b661d8b059987ecc2ba6) (ReplayFast.packedGroup 6 0x15b52bca5d44ef8261f2f391e9b84a8a2749130af09644e12121e712fc15244e2f561fab069585cac18d61dbb0af58e302dc270b1504408d1a47ace1f55065987acc2b2a1f930f2994f742b961dc93f585084e3c1a2fd2be09c5ffc3ffe15b52dd195e542c6e15af06579b38c3d5d581386a08de84da42092b0f4490072c0271edb0bf25004e2ffe1fff042c9af8cd3c61f5704eb85f5c2cae5ba3367187f9ad7c71fff0b738239cb7460ba736318799c164a0ad10bf28576c115615ab05759fde41a821e20b4f1c5ffc1ac2176120718910c4cc617e50f6c82c94b8c615b52dd19898ce1c64ce325719b18c3fdd4ae3849187ffca4c61fa30fb19b38c559a0beeb671c783449654ce3849187ffc17f62849055583234151a17bf0fdd820b2e1c73ae90bbd5438e197e1f1f0b785038ebec677632e3157d8e2b6a5ba333b19dd8e164a74630bf259d8e124662631bd0824ac3e560cab0695822ac15560a1b052d87b6c2ef609fb04438316c4cc617e50f6c83294b4c61fa3043187d8c3e7246630f7e824f4117a60a31416878a414f27ea2a331c5ffc559a1feead31c248c2ffe526305ff8c002a4c728e121315898ed8c60936a131c58b42daa3c10ae31c27bcd8c769232e405318e9d460a36ba31ce1ec3db554638b1682af43dfa15fd054e9018c2bc2157d043587aac3df540638f6c823642fca179904ed85cac133557a38b3899e8e171208310fc882202b74715b516cf92e8ea77a3acd29d1c2e243fe608810f2987e442ba60830a6d1cd89c78360cb30f598d80c19261f930f298220c3b1615cb0ad685e0c3b857ea38537876bc2b6a2acca751c773cbbfa0cceab51c7bf4153a15fca351c5f943db609db069585cac13d61e870b7882e343fc57ca38fe99c404d9470bd30fc9832cc667d54a385c483144106144a38f698574c3f261e530bc987acc667d50a3a2e19888ac147162d049185b5457215f238bff9588c13ce15e7319182d341a0a08850f338219c2e4a602316e28de12c64762230fa69b48cc3b95d23b4918d7fada4708a50b928299c3cce69231aff8219caa7a2a40b491c788c19661eb30fc98794c3b160bcb0ae5952049c470ba304218ec92ac471e8920115988e2ffe390105c98221c2bce1db7045587cac6f416223a7e19770c114a15893a119208c6f41742384738299c2b6a65c30433828843b0248238f06824ac4c4a0c2cb011c28843b0140239bd0824ac1a5609891bc253f0e2ffe15b70edb82e9c196e15b5049182d34bb8608a50552858dccb867d43061b5770e169a6f42b6e1c7a143f0a158505c289272cb870bd92bca5170e2ba25e4332619e30c140a16e53e618239c1a8209890bb087cbc55d20d2b0edd92b0c189e0985283e919f414dd4ac3bc2e827bc150a0a6f194a919f2f9871f4d266187d8413cd4cc38fb09d6f4897954c38695826aac98717ff05c99050af187614305a697d0c12721e390473835041a424a3d04d557d0e3d126f4386a09dd0a9e8717390efc5dd0e124616d52f6e8aba28e87097b146c5ed0e124616d50f6d85aec13f617e5042682f8c2bf97d4398f59c50c12561f2b0695822ac3b7609fb04438fdd41059694384bc8320c131d714398f58b20479a161438bff9050eb73a15e6bf21c5f1410995e438ada8b67ca4f20c8525215590e12560d2b04fd8a38443d55a438b42826143b5d4a438f58877cc3fe61f930f2982f4c2ba67334b621c788cd086791505498338c178544438ae58794c3fe65278b421c788c167a173d330a93794714940439b349fe0e41ea082cafc1c248c2ffe16d525c187bfc10c609e705c987ed41272350ca5c1d14f4140a16e504f282d948a0609b53a819ac0ca30653bd2e8185a1493061fb52efe8799a930717ff2efe87fbaa30717ff27419740c170a1db70fda82e9a9d071e230bff9120c3f6a1db70f42856143fde176f1ae68c8443b82665510408348c15261703264a82b143b1a4484a241c788c174e1e850ac28799c2cce35cd190885e4cccaa20750fc98348c15261703264a82b142e2a2bb522425ac0e2ffe63030af3876d411cd63038bff87ed4176a09beae81c5ffc10ce1fb505a75d40e2ffe167f0fda8339a8a070b4d0f588788cc77a57fd0b8687c34111a08a3045f856d4a4060b8504c282adc2cde4a033d01c2c542d220c830f3a5280e3e165a7904455480e149e7c03375e82adaf80717ff05e08b67c759a1df30ff98202c3f261e5306a98334c3c1608cb0ae9826cc667e7b8d0b3082cd43e6a0a950fde55ff6b4fa6cfd0ae892bf493fa09850b429b7f4bbfa08e72b3e829bafbfb39a90edd577f62b6a4dfcb6feda7f43ccd4dfdacfe85e4c40ea66550fc98340cfe0959fdbbd68788ad3fb567d0ed7527f6189e08670ada825849dfa158f0542999f4131d4efd8f119ff94fa6a1df3384887e4c1a4617932c5652bf6a77a08e72b3e829bc150a09ef3c2e9c1f2d9fb17ff3f3e825a4dd7a5ebd065b876dc2b6a1e23066196df43c6e0a85049b9ddf4e1220d23042188692eefb235b044094c942f263659231a56df61172467d0edd85eec3f760d2b045582aac3fb6093b0f9d85c1c2b0e175b05fd821143da20961221a881943ec62e6905c188692fcfb427d05c282614174e1e372b3ec2584ccfb3225233ec20b43d1a645cad3edd1f4f8fa427d05c2832dc2b6a72e4a13edbaf4186d7c7d84b49baf4196e15b534965d1f6bf7a507d062782f048b7a09ef05428ca5414dd707d8bb087cbaa0fb09850b42829bcae7a09eeafdec56d4fc096fbdb9a6859c29f7b1eb10bc98294c3f2616530f6987f4c2ce21789064885f42a77b15b5336658ef63ec20ce7225e825a4bd7a0bc13aded3af4837a1e6722ded8af42c861e51041888b943cca433d25c0586f66cb20bd2a0dec2a14652a1666af5ec2e9cdd7b1585113953af6e57a1e6705428599c162a6abd251e876ead57b082d0f4691172e57b785d0b708299ac57b1dd321508354c192608430ee58770ae97b0d33065987f242ed144bd8bff8339c2bce086705c2826142d0a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17930ec587acceca54aab8f589ea2c3c6a672b058085c042c221e110bd887ec411ae15d70fe887b4c2ba61dd30fc98794c1aa61d8b0f5987fcc3b961f6927c0856b43e3a4372b395c7ac4a3960815060a82854135a0a1f05af85b7c17be1601045687d543be60bf30bf987fcc10161f9306298594c3ca60d5305e987ccc2b660a73046582f2c3f660a0b0f798574c2b9609b30fb4823a4b0560a190b0c8306417d20a35062c950ac2ce217893d05550ae3c460b8904b28238c5949582b8f5885ffc8f9645cb0f50878642ce20b8929e5820c42f7a0b09042885c24cb9547cb8f588788c2e7a091905d19ccd4a7971eb10f1182e241a4a083104b28214416120a1332e5c25642b5145cb8f8c828d42f4a1fa50618829d4178551cb8f589b62cc1960b490fa485ddc17ee0a010656823a419660ab30f59826cc3f260c530f298354c17a609f30fd98574c101670cb0b389528c172a08d50faa827542baa1718b865c7a842d8a0d18b065d912c9e967f4b8f118768c3f7e5e72a7a5c7ac43c46754b052287a7cca66563329a587da49f02684aa9a5c32cc15661f93062994f743f660b3d16505d52e3c465e730fee824b4fc96684b0fb4832cc3f26179305e99062c11017e4baa2587e4c2f260bd304409692ccc9715d30f2987fccac655a4b8f58897ac2ce21ea10b6285e243e3208310fd98290418a60ab30fb45512e3be65632b225c7ac43c460945051e979cad0971eb10f11822743c823cfb0440856b47282179304298294c3fba0a3d0fc98314c2ca61ed30bd9857cc3fa60b952a51859c43d426632b6c5c788c3d5a0bfd0bfe8779cd3161f930f658570ad3171793044091a2c7ace08e104d75062e3d6216410f2087da43d661e530ae9897acbe15468b911887acaf5171e232b8585ab43d5a0bfd0bfe85a8c3d4615d70adf856d43d624f0b046a877cc3fe6080b0fc98794c1aa6179305e98574c13666133044057c2e2ce21789041853c2e2d2a770b95238570aae1757f33e8598c2c13660d53040594c2c2b6a680aa985c57dcdfe5630b8fb485d24c4157d0b8f5882054182a0a15050f82d7c12be1f550ada877cc17e61ff30fc98314c3ca60bd30f058282c2ba65a0b0b3887a842f121fd53d05c77c418615a0b8f5882e2410620b090f8482cd2c4171e2337f9856d492a6083d061e9202c3c8208810bc987e4c3be6680b858a83352901708d50ef987e4c2f261e0b0440821042e696ff38b8f85afc117e53d2abf9c7ac4160217010b088784411ae0a570fe8856d43da615d30fc98794c3b161eb30ff987da49f0208d5044e856b2b3e71eb10bff979cc2e4208a1063882e1c2c8e1dc7045382004fce60bc136b99ebca8de70c95046a5ebcea6e648f30ec582e2c2f161f9306298594c19661df30f65857cc3f961f692b3987c74f1e70b150faa9b40419a948f38ad69edcccee61df3040587e4c1aa60bcb04d9959cc3e3a1f68b3b9d0dcc2e3a5632bdb9c572c3ca61eb30ff9906cc3ed153739798995cc9c654373ab3982f2c3f2649b2b6b9c2cf43b924f8115ac85c62cae71d8b0bc587e4c2ca617b30f6587f2c5ca21ec50b9e87c62fce77eb30423579ceca6646733139539ce172a171d2b39c788c7b8a1dc2a339c762c79f61f930ee0832cc3ed21e412b19589ce3d621e230bff91acc2e1a1f0d0ffb87d7c2cfe0ce73f5982adc178249b30fc985e4c12e60cf30f4582204d76673b30ae58794c162a1eb30faa93e04a7b96bb38b28826542ee973b3858a87d54a7ba15950f2085904167a1dc90f818ffdc2b860bc32fb4834e42b4a1f78a4d9c32cc9f021f690ad6906ce113a5632bf59c78347de55eb3a0968b944167a1ec5068182a4c2dc546b3b2598c844b5671793052987e4c2ca61ecb0fe590ace3c4622e519c282e8c182617833c19552cef5721dbab259d74cc19661eb30fc98794c2b960b1519c287d546c061f0329ee57cce3c1a1fe6b799c97ace6694f33a2e197e0aee671617067b8203c3f4e094d0616876ec1a5609eb2999c7d842de163338bff879fc7de60ae6ae99d3e043ed215ad0b549fd4c110165338ef98202c3f260d530bc98762c136632113b29584ce3ed20a410418978ce171217890b38538ce2b5a1e952b19c2c543ea966338b6287c628c675b752119834ac13d616f117688f4846da20a2ca119c5b543b560c6b0475876ec1822398905d0590ce5512370505585e0ceeb6a15acac19c5ffc3ffe17cf06339514c185d60338bff87ffcd6a653d304e7829dc3e8e17cf0633830bc2c5e1dcf04a4824e417266c52a9e9c5ffc3ffe17d924a98309c2cae1df706af876fc197e1f1f055f87afc11ce09bf04a4824e417265953047283594caa6755334a990b4aada709eb0ef585fac1a5608ab0f55827ec3c0e167b05438bc6285a709232069829bc2b8a1dc52871827ac2fd60d2b0f5585dec13f60a87293185d8c16263784a069d9e4c3c457f538bc98254c45ca1f9306a9832cc10964f810fb496d4e3e3a15acb5a9c7ffc86a617d924a99ac0c157d43538bff87ffc2f9e0c670fda830baeaa70cb736319084acaa709090f389428cddb9595385509e94ad2a7685d2e405254e2b6a2d9f2329877cc10161f9306a98762c13667653a7c087da4cca72ae10ad65194e46b60880bd29c5ffc3ffe645304e7829dc2f9e0c670617858bc3b9e6c538ada8b67c97465453b671828dac8a717d930c99664cbf2615b52dd19ee4caf2a08372ec9856142aed5f938f119718cd8c60a85053799e4e78360d2326d15ee4e2b6a5ba32bca9120cbb267d93313182a143c6d7d938f429364abb27282d059e8e7fa9b2717ff0fff9b18c17de1fef060f9b38ab3270d5f2dd19b18c3e6e1e850b775864e3ffe6093218987e5c123e0d5f046f82b7c2ece15b52dd19b18caf2a1f370b7782cbc3c1a0ad10bb082c942fca1edb0aed82f6c1a5608ab0f55827ac15d6087b0b788a624196160938b1682b243d921df70ada96e8cd8c65795041b82ddc3cee0ad1059285f943bf21edb06958796a862740133a898239c14ce) (ReplayFast.packedGroup 6 0x684793c89011c856616272fc38339a808f17ff0b3f90acabf0f0b930fda95e1c2afe42b2abc3d1e1c1aae42b2a3c3dc61cdb0e42b30f588788c161a170d044687fdc3ebe4d8d045f5b61e2c5a092304b6835b42c7a0d6305b182eb4b22643db23ed5c61e2d0a09853f43857bc85657e87b743859bc8c696e878f588788c8c6a1f0d3d0159a1efbb647db04fe824f42b7a17a10b1a822d43d1a0c4d0416876ec4f1217baa643c2614f406166eaa43c788c2ffe1fff3cbd9441c107a0c3d04d18568c2e4e16ff04ff85dfc3dce16bf0fe782e4c3f6a09390ada9cc1cdaf67b9b04a75cc1e3d621ea1044085e4c10a60a530fc98314c2ca61ed3048587f4c2ce20b89041887c2416121f34a883c7ac43c4617ff0fff96bec3bfa16a30f5187a9c17ae0c8f062f87f7c3afe15ff069687cb416461dff067f8779c2b7e0a2f05c987ed4127215b53bed831742eba505b253d87a841102179304298294c12a61f9306298594c1aa61ed30bd987b2c3fa61db304259fd6c2ce215a50fd2859943cca0909041885e4410a20b09040f85a14e4767ddb049e827f42b7a759905f4826bc16321da9053e82c94139216e91fcc951aab5f717ff0fff98dec136a15b50613876fc157e171f045f8773c11ce09bf049c82e4c86f670fb36bd96e6ca0b570fb8eea857541102179304298294c45ca1f9306298594c3be61ecb0515857cc3f961f552f5985c741729637bbebd90dee79f62790bebdcf3ece3764d7ab6bdc25a48cf54d7ba2bd9c16c19aa585b17a6515eedf3608bebcbdc7ac42c221e11046b8575c14ae1fd10ada87b4c2ba61f930f298762c3fe6279110cf519ee94f60a2f0fe797e6c3b9d4a7b8f119876c3fba093d0b9e82cf4897609c90f1185ffc3ffe69bb0bfe8200c3d4e0bd7064787f7c3bfe0cff0ef382e4c3f6a77db062e857f48fb609fb0efd85a141a5608ab040f824ac2e3631eb044087ba42f260853059487e4c18a61ecb05799fd6c2b4a08f8b4ddd06eca37671bbb7cd85c7aa3770881311d8e042837717ff0fff826d42b6a0c270edf82afc3e3e0cbf0b2b87afc2e3e08bf0473877dc1abe09bf05c99b4ec8fb60c5d0f6e9c50ccaa65484a25dc5ffc3ffe675b2c9d826d42b6a0c270edf82afc3e3e0cbf0b2b87afc2b7e08bf0473877dc1abe09bf05c99b4ec8fb60c5d0f6e9c50ccaa65d3baaec95212da77168504f78220412a6665506a98297458d1593b8f11822042f2609530fc98354c16e61ecb04259e0ece4760985311d856b417fa08033fad87dbc3f4a16b8b91dd08ec2b5a623b852e97f6a847717ff0fff87a9c17ae0c8f0fef877fc19fe0b93341d5e0ee3bce4f9b04735a0ee2ffe5fdb062e829742b5a1dff0fda91f6abfb777db27cd822fcf3c977db8f1182ff42ffa770aa3edc57f413f61dfb0695822ac1256171b18f58bbc287b755d926425f76e13f61dfb36edc34ac1156092b063d85c6c63d62908bcedc5ffc2f0e1fb506535276e2c5a0cc9056485ba2c3b74f5b264c8788c95b60a3d344c82264174a1718b36dc77ac47127adb845587cac63d56adb8b328770a95b708810bc98294c12a61f930b298354c2f660c4b0f65876cc3f96084b2c2087e94162a7f5b3375856b414ba616b21595fd6e3c460bfd0bfe8270a9eb7665b3dad87a7cceb71f9f2fcd85c7af6b71e232ead830f42d7e15b51f0d87e4c18160b15041a5756ec2d61e2334ad87ff41a5a211b069987c2cf40617c8b4adc22042f260a5304a987e4c2ca60d530f6587f2c109615ad04ae90acaccb7172d0f9697e6c2e3e08bf052e9f16c1101525b8f6987b2c458a0c30be2dc5e4c14a609530fc98594c1aa61ecb0fe58212c8565585b8440823542e3a22e4b82dc846c3be5505b86278785c129e174f2fcdc56d4df37088127cdc254c5b3e579b86a98297412ba2c68bdcdc5d74b73717d925555ae6e12d20cdd04fe856f4f0360d2b0ff58286c1a3609e90b7487b0413920d29294d9c66cc3360b8136905c66e3f8e165f378d5866e3d624e9b0bd096a6c2e4267e8a74dc2054182a0a1504af856d471420b54ad4dd0a6c190a09b7304d82e9aa53717a706109b4828537709b2a4d85a84f16231eb324d8319aa9375f1925755926e12ce0ce70f738779c11ce15b52f8d5c26e11ae15a7304dd17ac63d616a13c5857c6e162a7e6ab78dc22dc2b9e1f670f7b824fc1a3e0857061f85cbc63d60c850eec9e2c42d427a1b06309b86c47020bd30be9820cc3f260c530f2987b4c2f66167305d9961041ab217a50520820c2dc3725eb05c487e443da608890fc9878caf437676b053088e0417a617d3041987e4c18a61e530f6985ecc2da60bb32c20835442f4a0830bc0dc24ac2f561f9b0f2d87fe42e721d8105c08278463d62f89160483044163617a10b5085fc42e56165b04bc82724dc325f192875917ac3f8e15cf068f8215c147e6ae933b5517aecfd24aeb0432876948dd662eb064c85ecc10e61f930b298762c2c9615ad0b8a99bae12ba5f78a375c788c2d461ea30aeb9aba295d752eb33b5828baa5d7676b3175c2b3c179e08cf290c825742b5a0b8b0bc58314c2ca608b30b39876cc13521de905ac543ae102a0c15050a8597c12be0cb50ada8782c65420834b3b5d6dac2bae656b04d756dae3d62756b0bd887ec410ae17170eec9d664a432095d06298f6c2ead7696b0b97995ae3bb2759906298214c1101696bb8b5825744821716bb0b593264f1d1616b845f856d4e5317e6ba73582574d88215aca735cf3ecf2d1766bab51858b2acd71da10f04599ae129a0c7d2c405e9ae2c5a099d05ce827f294d709230616828b41a9a33a0a135c58b414360a5b063c859e4143a1e28aa35c58b4124609eb044d82e6c3f361e5b063d85c1c2de217e904ec877e411da1e7d0b9c85d8c2b8a0983045e91a8ab7570bd30fe987e4c2ca60cb3052985e2ceca57dab852682e8abb571eb13cd5832cc3f26179305e9916aede660880bcd5c7ac43ed24f813fa9822042d520a4112f5856b41062178b0bc48c4e2ed571ed30ae987e4c3ca6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40f786a087604124254c3049553dde3d1209890bf292f341859477785029addc149e5a76b5bbc7ac4130a5a4306b7859bc112e0cc70b0689e449fce1d8b0bc58212c10a21f930b298354c3da61fd304a99bef2c2ef1eb1272b931dcc4ee0a052d3b82614b4860d6f044b8331c9fad5a778f588785c129e0d472feb8263ac4ef45b73e0b8785c129e747704c7531de103270b6ba3bc5a3cac2e0c11258b856842f4209fd14bc856f43d1e0c850b0689e443b160b8b0bc58212c3f260c530b298354c3da616730fe9876cc12a65ea70ef48d26c1062088105c0829048cba0c2505ac516de3d621fff12f88be24b6ae6c17136283044e16e16a10be78345c3f9e17470642858344f221d8b0bc58212c3f26165306a987b4c3fa609531a4d919ec4bd616710f789145ac96f162d0491858f41a9e0b6f04c291f6ae16f1eb1399b85c8411420d4706938331c130a47db049e8257414ba279126028762c42220898b99bc7ffc9c6e6dd70f0b85d5c112e098517c496d5c18220a570642858344f2216a10ada9e5ec3b161e55052a87e4c70a20c0b3343538de3c461fdd041e830f4147a092d04a7835bc130a2f892dab830442d7e0c850b0685a842f4215b5341b9521c14aa60171e5085cd2d06f16950b9a8782c3f260d330bd993c5c11315fd785428563c9faf27910b068762c2f16084b0fc98594c1aa61ed30fe98254cbd4e349b04189cd34834d6dd78f5897c5c190a095d13c8858343b16178b042587e4c2ca60d530f69834cc2f661fd30ed98254cf5ae17c92c2087a84af457ad7849e857f413f60d2b04958d96c86f562d7abcd8254a85af0c8535ab5f35e2c5a09230aba9145c3ce21ef1060482824ba426d210bf2820b413d21f410b89831343eea0d1b0bb1834ac3ec608bd0f71831ec4cb2781aadabc82248a8d6b578f588257414ba27910b068762c2f16084b27f387e4c2ca60d530bd987f4c3b6609530440829443f224c052d21859c48fb61ea1049e961029caf1eb10f1182c34111a1fbf043f8293c2cde098523ed8be244f22093d06088762c2d421f930605828d42caa0c34a22bc5e3cd9ce1736ac2bc351cd9ce0846a42bcf7143c45705785279b39c156d60578f1185ab415466be6afcbde80c4faa5b16a7cbc5ffcab2e0c8338cb87e4c17a609732f5385f4413a60c530bb996c5c2b720b39057691a5c1a3a1f5caacbc352c16961f930f2982f4c2ba65ea70be85c65e2ffe1ed305b98352c3d9617d10adc8799415da09c3048e87d728d2f17ff0f698274c2ba61dd30fc98314c3ca60d53067985dcc16961dcb0641856e415da1f5d048e85be42b4a09c2a44bcd26c2f264fbd0fc982e243da617d0af8bc9e445022349aa78bc2bb42f9177178f6985ecc2fa20a65068c5ec5e43aa1fc0ad8bc320c3d716b178ac682fc2962f09fb17d09f45aa62f1ea1318bc5e2415226916be8bdec9444215d178b168248c18d6096b069587aaca42d45178b7889aa413127cdcb48bc563418620bf104e98314c1465411784b9855cc3f2616530f6987f4cd02d56178b168248c18d6096b17c4834ac3d56168f290bc31ec2e0e17fb16925f05e1a8e1747360bd1f6c5f122389136283044133215a1313485f92d02f5ea706185205e3bb23ae1164887c62c02f0b330fd985f2411315fe785898f782dfcf0985159053f9e3b16178b0fc98594c3da61fd32f53820c2d7cf1e230bff87ffc3d5a1dfd05fe85ff43ffa08030b5187a8c154e1ea705eb8323c18be1fdf0ebf857fc1a5a1f2d0f91877fc19fe1de705c98252412721fb5317385cfaf5cf1eb10b288314476014ae786168f484145952e784e082202c5cf4ce705db9b39c2eba174eb673c588441094ce7864299a9c2b6a09550b2a856fcd2ce1ed304e98774c3f260c5306a9856cc16661fb30ee596d9c2eba174f04c29e71c3edd5b678bae9fd6c2e9e1fa53eed91f6c127a79c70be487dbcc64e756798f587cac2d5608ab0f559659e110e4742b4b3dae9c2ffe67a70fb79f19c17a617d30fc98314c3d960ccb0bde85d74b68e7f5b0ba7820c42b4a16653eed9419cae8e09fcbe33d7a9c18621eb10bae85d3cfbb647db04fe824f4e84e088112f582a442ce150678be987f4c18a616530b398294c11020a410fc083562cf4f16910f3a830c4fd4e1f0ab5d3dd69c3fa61653052985d74b68e174f041885a14db02081ebad3c5d742e9e168504c28207c3ede69a78f5897a9c1862083106489069e10a21670bf53cb8e4bd4f5e330f585ba9e2f0a7ddb2b218c7ac613566a78bae85d3cb68e6dc70fb782614fbb647db04fe824f42b7a6bc73a9387b4c13a615d30ee987e4c18a61e5306a985e4c2b660b330fd987fcc3b9617c904e187e94c64e31eb0f9585aac11561eab0443825ec51b27a470adf58c9e47122f89060885a84cc8e584105175d49e106217913a1382204170216410fc08760416561f2b065585aac2e5608ab055587aac107608bb0b7d8221c2e76097b146c8926c2b7e20653a328b9a4189a08b50f0588c84f48d74278f588294c2ca61fd339e38c7ac3e5616ab045587aac110e097b146c99f1c145e54872f23897ac784967c7849198504157a17130bb15af1e3d82349b39e3c8e245f120c110b509991cbc8e0a2eb6e3de71c790e349b0bc987e4c3e167a02bce3c7ac43da609d30ee99cd1c3f260c5306a98207c2f260bd3053985dcc3b96168504408270cfbb60b810ad287e942cca09fd0f5c85ae42b7a0c9104e4859c43b02092b0f9585aac1a5608ab0f558346c110e097b0b748926c51b20b2904d78a36c2b7d574784be826bace8f179305e99451c11015b478f5882e242f126946b9a3c7b4c3ba61f9306a985e4c19e61dcb04408270c14a215a5067c5151efbb609fd0b3e8e962d28f1e650b38986f4feb551478f58897ac18620c910b385791e2f2672470fc987e943d967f5ab323c5684c4d26140bd23c220469361695058a82d52e48f1793052987e4c2ca60d330bd9876cc2f925840ba23d111cd08e0a4f2c235111e3ffe0bbf2c23c9e448565) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ad0b8a9c77c3da61dd30fc98354c17961dcb242b9d6d2f3bf17ff0acb9057c2f3d49dfad219037ae3bf08312f5382f4c3f261f03228f57b7e3d625ea714b09457c186156df8f698574c3ba61f930f298354c3b160bcb0ff98772c90ae1f5505e18770c2e2a173304d99b67ac9bf664b246f97a9c17a61f932a255237e4bd6475eb86fc32cce97a17d90fb45037e2b1e0a8504c757d7e2c821e41041882994bd4e39550fb451d7e3d620c31041885904162a1f550ef987e4c17a6715ebeafc7ac44f221d8b0bc587e4c2ca61ed30fe997a9c18623cfb12f59c57e2ce2515f84f8857c4c62d415f8f119b17c17fa17fd0b5196d1c8cbe0c5d35f35197e2b8615cb0ee58794c1aa61ff30ee99f17c1061425f920482202f8bf77db0b20958cad8bf092324cf835142e8a09c7064f855c42ee20d67133187b6c13b61ddb069585cac1556092b04f5831ec13360bfb3ecf82e3c2eba639f174699cbcb74650e2b1cfd6e6c2d9d439fbacf8abc2fb3f31eb13625767efbb6659eb6cfc788cc3de15acbacfc2654162a36f0b2cfd9c3cd33d459f84409c07c2e2a63eeb4cfdd59cb6ad499f8aba82a84c33d519f84a6820b2c33f654f33f798a7ced3e437ab74fc797416ba15acbb4fc7ac44f221d8b0bc593f9c3f2616530fc887b4c3fa67334b14fd847c3d62631f2e4fc56d45b3e4443362185a54a4f21df30ff987e4c3ca60bd30ec582f2c2ba65ea72b39830c44bd608310b38829043f0209f10ef89f0142e2a15ad0bc182c748271631f858a9747a863f1dbb36ed85eeaba3f7d6f0ac682634eb5e1f033d0f9147e3da61df30f6587d5417861641288fc79941061611fa30f82c54fcde3e1b0fc987b2c1102561f8529962248565461f8ada8beeaf43f1f9305e982f2c6b02721fa42b897ac17861dd306a98772ab83f15b516cf9c16c7599741f8f69877cc3d96525b061887d543cca171d3c195c07e11021793042998fbc3f260c530f16877cc2be60b950faa59fbe3c6a094d275783174aade0969236794fbe162a76eeb1f7c788c2f260a5304a988b943f26165306a9834cc19661ecb0fe58212c90ae15ad05e1987be2f061f1d05d187da42ed21703205a5dbbecdde61af3f3759bbe81de5aef2a5992bbab5df554f297792bbe105a1e8d253754bbe2c5a09230edd82eec1a56172b044d831ec2e0e099b339782fb43dfa097d0b3e87fa42ec617c51746503be2c5a736f2db78299c12fa1efd05f6962041a561dbb35b756dbea9666b6f841687a34fadd736f85ec90dbce05e6ca2a1b7c2f649add7d6f906e87c0c160675aea6b7d062c68d21f54aab7db1bc10ce456f858a952cc105a1e8d106e87c0c160675af25379f9be3b160b8b0bc587e4c18a616530ef987b2c2be61fcb273987d5294df211b0ef987d5441ba1f030ad685c74c5216c6f849185b54aa7a770f1e68820b418f6167b0f46834ac11560a5b0b5d85dec13f60887058a88374d57a09030b3390ebc2f46167d04269498c2c1208090414825e2875f09230bb18f844171a090927995d6be3c4661af0ad6856543eaa1df31c5287e4c2f060bcb05d1586be3b164fe70fc9859043be61f54a757c7ac4f25e553d3b87820b43d1a0b152a5789e443b16178b042587e4c2ca60d530f6987f4c12a645aaaa57daaf441ba166704819ecbc13f61dfb0695822ac12560c7b0b8d99cbc145216e90af485d043b01672f8b16999ac11d97b2f8b168248c2daa15fd32279d0bc3bc60d2b052d85aec2ef6084d04de8582410120c1d04bc5e4be2c5a09230b6a91b3c2bfa09fd3227856f412fa4dcf2a179d0bc1a560a5b0b5d876ec2ef6082d305187a343bc6084d04de82c5441ba1609040483074d285742f863d9573aa85f5b9b046782f6489467bcf1e7d82204e05f1793052987e4c2ca60cb30f6587f2c65f608e9242b856b413da0bc2bde7cf59c3e520cb30fc982f4c2b660a732f53877a410621f810f2c5373ee19e175d32e75573e2e0e28d8b2e7c5a3c3d1e1dd913c882e2c10964fe706298354c2ce6095304409a03c14821f813bfb87a941ab146cf8b6a827ec2bf60bfb069585cac1556092b04f58226c1876163b063d85c1c13361ddb0fdd82b54105a50cf2a279c33e2eba0866a867c58b41246544f043382c54d57a16672aa7827142fca7d4f04be859f418fa1fe90bb1823b4157a16290ecc5f53eb1020cbd0b1487a247e821f98aaa7d6e6c18cd654f8f588788c2daa0b0d0b86822342b620bb104518339ca61e1e3504a691c3cee1e0a4f24c782064ff1e644f04fd82fec1a560aab0495827ac1876163b0b8387eec15aa544fa6ee8d102c89f162d0491857f413fa0abd065e859f418fa176328ee823b2ff1f748538c782384115e44a31eb382f643e520cb3055987e4c18a615b305398234c14161de904d09e63c2b7a16590f2c826943f020830bcc7c7bf4127a0b15051a5263eb7360bceb8c7c206479f608e104579128c17b2748f0ade9723c3f260cd30569856cc14e61e610ef48796412b2172904d28354410615c8f8fa9832cc1816608eba47c58b43dfa0bed055e962041a5609ab0edd820b447d63d60b047ccbec17b215ad0474857b43dda4b00bb87df76c961e670f90448f3428e1f0c5d0bae8293cfbb64b0fa3ed9703c13f9530f845f856d49f3608810b4a9183c888652793e01877cc3fe60a4f0fc98794cfbb61e0b0ec58574c73420d35059a85c543f0215ad041882c744589460f862e85d744f220a4f05c59f76c18a609fd0485856f41a695c0f849196d5c129a553d0b3e8c7ac105a1f2b0ef18affad01f1d8b0bc587e4c2ca61ed30fe997a9ca28d5ff78fff82efcaf022790bbfbc7ffcc96e61770f6091ddc81ee0c2118f591f6cfbb6092b059587cac2d5609fd069585cac11561eab0ade87b6c2d761dbb0fd58221c12f628d9124d9e3dc2efe1e270bab82efc12de0caf13c88321412ba160d33e382e2ca20e4fe70be78314c3f220a410fc08776481821673049283562f1ef09230b6a857843ce24042b87bc3214f2f550f78fb1855e4d735) (ReplayFast.packedGroup 6 0x249b065787765ef821e4f0f1fb3f062eba160d6e207df0663d69700dbe0c7ffdf6821e710f78a6f05f7820c850f5b7ef063ffe6ce704428793b37831fff556087adcd9ce1e4f6d60aee043c7e1fff4ae0827ec2ff628491008834ac3d5615850495825ac12de2e890bae8f1ac17eab380cae0c7ffc13fa9c4140e08c8442f260a5304a987e4c2ca60d530f6587f2c10966e9f60e0a8705c3833ceb04b7687062b0aaec0e0e0c2fd4856581c1f360857142b0aaec105fa85d74b2a5aec1849190dc45a3208eb0589834ac137616ccf360c7ffc12debac105fa85d7479d5bac18bae91a03b583082178608de83d583249b0af06ab063ffe15d177a088ee5f1821e4f0b06b330463d69501055f856d4c6f66bdf2ffb89e45098277f6e660c7ffd770217cf4e2096becd7be5ff713c890b5d098317a5139d7e30612d240f75dc0a71042c1aa8c18bae980cb91830c7b0b83ac903e183092b0f9585aad2a020d2b045587aac13f6088704bd827f449366d20f7a0c8ee46936179305298254c3f26165306a987b2c3f96084b0b069111bf6831fff53208793cd9ce1eb7064288ee42c1aa5410f608d26c2f260a5304a987e4c2ca60d530ef987c2c3d961fcb042589e448c6a0bef0b4296d5c157e15b53a236950792829e815dc09ec943ec251070afe827f417029380e4a0c308463d6b041049587cac2d560d2b045587aac3db609fb0ef58221c12f616f159209441c3d126bdf2ffb9addcefee1f450bf26990612d2e24106a0bde03f48309eb0ef585fac1a5608ab0f55827ec2cf60a875920c57f56e0209fcc920eb10449d1e241dcc0912942bfae84146207f1063cf2cf8104bc771061782570ace20e54045d01ec4185438a36358830b6504729b70b1883b041178885d8413120c890ec082cac1956172b0555822ec2df6173b3c327a1062c5a1d9d49c0bfe05c082b041ca8087603a0830c89063a87bd3c08308550fed834ac13560920ffc0cde84165695010b95820ec10a9af818542820139f030a850f9c63e0613127f82fbc0fea053d01b7818b168248cc1461ee3040e823ec2b0608ab06036ee06ba2e0c11258b856842bfa09fd49c0825853d01b3818fff885e43d6d93818b6a8760412560b2b0f9585aad2a020d2b0b95822ac3d561dab063587eac110e097b0608adc0449367a6105d061606108a173906026e606894a09fcecc0c5a441906b1815f8094c5c9f2e17813d8b6c606118abf0127cb8214414a23e1b564087e4c16f20b732d8b67a062daa16f104f5877ac2fd60d2b045587aac3b560c6b04fd859ec150e8280fd40c79c412c216d50ec0824ac3e5616ab0695822ac3d561dab0635827ec110e097b4140c30442bfa09fd5b8082e83390374650f7a7b2072e0215fcd640c7ac42ce23e1b061987e4c1aa61ecb06159215c1385c48185489eb9b09031e230ec582f2c2b5a0d0305d17a206145a0c2d0ef197f9b11031eb10b9087c8411421747066382b1c118e08c505129205b7e0362bd6780830c42fa20a513d8b73c063cca5ea730de82f0b6e03162d12928248b2e03162d04f4857a4f4d60c1d04767ec0665e22e452f53aac05d603554d04186ac063da61dd30fc98354c17961dcb112264c0610964fe706a98594459f583018fb39c33cdb7dbd01c700b64045d019d018fc8859c3da037b9b0ec76b4063dee1fb73dcd831dbea03178f0b2f9ee6c3d9d9501849587cac2d560d2b045587aac13f65966ec80c2844142e09970bcb8355c15ae0bd704b882c5dcc0209170bec9e9fcbf7e657f0bc593f9c79f616530fc887f4c7d818e01b227b300417f60aab0fdd9467bcc03553d28cf87a34124616d520bf827ec2bf60d2b0b95831ec2fb61ebb0abd821343bc609e3062b87c54162a157533978587414527d5f222e8325b9803644f04fd857ec17f60d2b0b9582aac125609eb044d8336c18f6099b0b2d87aec3bb60aa12cff8ba04142e0997050882c443e220d5705eb825c416e24bff047285b54109a0abd33978238418521fe90ecc52ffe11c209230b6a82134b4fe17a3055e8858c2fca0c970b488320c822e60ff3c7f567fea3fe2e810b6a825c4109951ff849185e8c3ec617c505c682af4c2fe0a11058887c44142e09970bcb8355c15ae0bd705b88245ceefe17e510b18325c2d220c83208b983fc11c278ff8ff485a943b32157904e482ce4137160ff85b985dcc3f260c5305e98274cd02d777f847087fa43e2e5d7f0ecc82f64cafe09c90ec58f3ec3f261f290659835a2baff1fe90f8b8766417b209c93cbf595fe2cba0d5d0ad65e5feba4608e9054b8d80c150a0c83064b585fef64a16f0a0bfc248c2daa742f0afe834ac3bc616bb0426599fe3ece487f2f395e9fe2d8a5316ad3fc248c2daa0d650bf19ed0c109a0d2b0f5d9d0bc2e5615faa63fc762c1096707f0fc98354c2f121ed304a99097a90ff6057374f5c1fe3d62178b27f38594c18a22138afdfddaacbb556fbfa0af96d1c2b861ecb0ee587e4c1aa6179305e98774cce8e1f6f04c282a142e9e4b81040f5b6fe2daa713f359f8239c2aea094d362f82d94b17e08672aa790afc13f60bfb069582aac13d60c3b0b1d85c1c2b0e1fbb0b7882b5494d67cbf0b3e8224c19ea1eb4a15fd4fbcc89d7cbf8491827ec17f60d2b055585c1c3f76176305c6820b2b17f096904c285a14897a16670f3382e242d2262bd06185bcfeecd6097d047687fa45d19673f860882d842b422f10ad9fc34ac13f56b3f8aba9867c8a7e0b15341f8f3ece03e0c4f04c28f86c14de1f930b489d07a8a7f094d22b75e4fe557e4e22ac9fc27ac2e0e4a6b0b785c4fe12121e712799584fe2fb259f2a09fc5ffc2bb22db12d1f8579c18721fd9058a830bc847e1eaead1fc24e410720a3906338299c162a423fadd590dbaf87f17ff0fff823fc127216e6ba1fc5ffc2e1e09390fd3510fe2ffe1787049c8329ad07f1eb1058a9f5bc2b1a098d3ad787c0c8a3e1f9305e982f2ce43e1670b3efd52cc105947dfae4f87ac2f7bf0d2b04958c7aad7bf64df0aca859049fce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bdf044085e4c14a61f930b2987b4c3fa65ea70418830c589025c1f22cf781465d0209bed028c762c2f16084b0fc98594c1aa61ed30fe98254df5c1cf91855c82f443af20b38dbc8f0e45ed220a470f238205c142e17a704a487bdc110acb9105fa85835a721cb91d9c88eee5c7221fd6d9c8e4e45a723ec610feb64e462ba2e39185e0ac6855a01c391840a83054142a15c705e38765c143e0b5f05b3825242cbe08850baeb16451d22160d5cc87164617eab9910f0685cdb73231eb105e0a24843eaa095f0ef982fcc3fe615b50fc98314c3ca60bd30f058282c2ba65ea72d05830c42ce209f10ef887f531d233ef30b9b7da463d62bf110f0082c842e420ca10438831c4170e1f87069382a9c12921fc74148822158522160d6148857442ebab1a1504870a467de60846c148c2fd4110ac091042382f042ffe175d50488206561422e810413856d4162aa491866a877cc17e61ff30fc98314c3ca60bcb050587d2c2b964857041a8ce14178616ed0f9e68246c27e1746e048f8a842e8e17d95d906fc463c46a31105fe85ff4154616a30f5187a9c2bae0bd70ef3825242e7ecb1105fa9815c110aeb110f0682edbd62315d105e09befb9623e3110ae887c141782160d302b9befbc623ec6105db68c47b7c215a70ed38259c19ce1ee70bc38221564220c677d20ac2857942a5110424829242de1a511d08882fd43ece0b157888857441782b1113867a0c04d07e5c1ef888c7834174db111a63fa1684dd3e28e936df6844669660a2d0f46a3844174edfe10fb382f05060215b54730638462ba2bfe10fb39c33d54229a110f60b684410120cb105a087603b4235f230b7866846b22639890b786a8463d0a15850f33889f42ccdb211840c85f65e8219211af5387f4c2ca60a530bc594b9ccafedae0ee08ee984a5ce095319788354c1096657efa08ec0443c920849052482e9c2de209eb0ef585fac1a5608ab0f55827ec2cf60a87146cb3f043ecdb011d008aff843ece70cf4ff0680477fc21f67333f8a0446421bfe1840687d9bbfc3160d0fb367f863ece59f329e982124149216f104f5877ac2fd60d2b045587aac13f6167b76206ef862b0a16b0edf0c25241542f26105088265c1aae0ad76d3087c1522429ce16af0b0f86cafe1d8b0bc58212c3f26165306a987b4c3fa609537af0d7a9c141afae0eaf0c2835b5c2e5e1db70b47843f261ed30f65820c593c20a4104408f3ecac3dc9e1b86f87da43e06166505e1747862f260bd30ec582f2c90aefae104e98774c18a60d5305998772cace60bc30f819b67b6dc30cb30f5987e4c3ca6179305e98574df5c30c310548b2483b5c31e65053297a9d9e020bd30fe987e4c2ca60cb30f6585e2c11d21f690ee1827b4b6a5bce18bc98762ccca59ce1f6b0b5d842d220a0d4470830c4bd4ecf0105e987f4c186608830fc98594c1aa60d3306599496c2f160c2b36cf623863c461ed30ee987e4c1aa61d8b05e58772c90ae2abf2b3982f0c1746178317e86bd866c4e15c90462832cc590e0ab2ebb0c7ac4cafe1d8b0bc587e2c10961f930b298794c1aa61ed305b987f4c3ae609532f5382ce53ac2dd61061885b0c3d720cc54e8082203bac31dd15310675862d228d20f6b0c7ac5c2c2657f06ae8762c1716178b042587e4c18a6165306a987b4c15e61fd304a99a69c15866d8146908324453aa16710b1285be3c2c316915f308283418620c8367806f986141a62bcef30c5f646c4e15c904628db539cc35bab7b1063986162ac6610f2e82d74dd3e35390b4a8f3eb8cc32d9f336694e8c19a9ba61c980a0283b4c31fe72f99ba98760c22ce2d530c248c145a35a106167c987a0c20bf5513087c142c1a91a0d130c7ac5b8c217b10bf3af186110a3ef2ee30fb184110adfa0f630c7ac5c5429c411f898221458e63ef31ca9826c43b620acf05d787b046f4236270495832cc1a561f930edd82f4c6bc1b06185828fbcba0c31e237bd0bbe84110adfa15fd08568cfd65bfa1c0d0a5a83bf430d3704dba4c83df431eb10bd885f9c110a7eb2fbd0c7ac42ba21f0548d082f051242e3a10b088784411ae0a570fe8856d43da615d30fc98794c3b161ff3374f8867bc74389a1207baee043f9e17d967e06f686162a0cd50ef982fcc3fe61f9306298794c2f260bd305058574d9242158d0bea616863be61ff30fc98794c2f260bd30ae997a9dd60189a1cb50b4685634340f75dc074687da020acec8d0c347c10ae0a3f049fa5c8303430d37715082b3c2fb29c410b8f8347c3c1a2c731f899254c3d823952cb50c7ac43c469721058685c34111a15b105d885c8c114682a1055b8fbcc17ea0a3f0baeb0a85c543bb8158508de838543c72105e760a879942160d051f6f2863b761fbb069582aac17f6c8c0e650c5ffd214208195dc087b04147e8921045f856d4f8066e9f05ae8762c3f261f53060585d2c3e7a09a1061a6c28612565b3f6d9064286179e17d9051f85d74fe9580a1b2bfbec03fe43179305298254c3f26165306a987b2c3f96084b67106dc86185a0b4d2c9f65c86fd66fb20f390c5d74b066c7218bec979cb0e431e7149207ec873a429320dd90c5d74b3e5db218f9585aac11561eab0443825ed6481f321851b85f657a4208b6c990d03dd77020a37045b85f64101abd218bae979cbba43e88104916748681eef120f690c248c2daa1e7147c0634863b16178b0fc98594c3da61fd32f5382f438a4309230b6a828b4185a1de304268cf041a5616bae490d5e8c3d618921ca80af403e243bb814e20a3885224352e70bc98294c12a61f930b298354c3d961fcb0425828359c43657f215963886141ae620fb10c7ac4bd4e1671042882f43cc43a8c1631069886d01e0880e310c573c2fb2da2132bf97efbb443178b27f38594c3fa61eb13d3fa740479f5b2218bff87ffc2efe1f7f047f833fc3c4e09270bab87d5c181e0a9f066f82efc2dceb7c10f72859243f120c490f5b85bc413d61deb0bf5be9041a5608ab0f5585f3c1a3609fb0f95859ec150e0c850afe827f451b2) (ReplayFast.packedGroup 6 0x76ab0abba99c5bcc216910f50b39855ec1a109db9082eec3f76087b0b9582aac3d5608070f4382fec17b615fd062e9daad4ce21e7704be8cb84171a1fe34d0487b642fc99a098be18760c141a0a85363182ddbe41308197df8856f51012dc090ecc688263d36099b4104c34ac2e560bbb5b9077026124608e506b285f14178ae409069585c1c2ec61e7d5204790262daa321cd204c248c1a9a167d0f098de141a5617ab049d87ceda08215e0c404c248c157a8ff105e2b14843b760d2b04f5824ec3e76170719e085bc418ea17630f09b49431fe309236778834ac2f561e5b0b8385d8c3cfa88f10f3b7efc61246bdf1055ebf7c43cee93f16778834ac1736170719bf8276327e30d6505e2827658a42262505cd7f7c617b2a5f0def8c5b543dfa15fb05fd85cac1556099b0f5d87eec3b3286513f21828b34be30923055ea47c4178ac5210edd87eec1a560aab0b8382fec2ec609fd062ebcbc323e309236778834ac2e0e176306a6b5bc4185a0c5d0fdd9433413f9cef18f4d876ec2b3215a1629075bc61a9a0c2d0edd82eec1a56172b04cd856642b4253013a8085d0c16ee0a0d2e917cbc61aca0bc53a8085d0c2f420b77051285ca4424a35fede78c79dc505a09d90abb82d9414f1ccf18491855f4e8ca08130b89be3c416ee0bf905428f06c2aedf8f1ae40828942e520cb30fc9829cc2f420d58c478c248c157a17630b3e85c4c3c2615e153b882ddd1ee2657f1aff832cc3f2615b30539b1dc31ee30b8b0bc58314c2ca616730ed9b1dc34ee31ed1060271dc612460819055e877a42ec61e7d7f38879db56e315fd5530827f316e31ff56e087cdc62ffeb97105088285c132e179706ab82b5c2dae09d705eb85f5c3b4e0b930fda824e56f220c5d4890828352422857165588325b0ae308b972f07e5c6d07e701edcb8c5ffd74e215a70bd38259c16ce0ce70f738279c2bce1de705f382e4d2242c3e14f387f9c617b20a250b94859633ce31f677d28858350ce20839051c8299c18ce723d209f822034ce3723d3651bd7830ce36b030b06ba94374e317ff743893764ea066b030fda82f043bfe1ed7058782e7c2bbe16ff7d28709c62c5a0bed0ff698fb43f32098705558766b58e30c0d4730731c62e561f9b0b2d9ad2368e31eb104298294c18a61653049987f4cbd4e16710b12821441111e8718bffbdec472020b930443877fc3dae0b0f05cf8577c2cfe16ff045587cac2ffe0b3f05e085d742c1a5ba370287dec715621ef70506baec32f63feb11ef579ec62c5a09230b4e823b4c7da0bed0bb18784c3df9ebb1f9d8bd6c357636dd90af087d043ff1f3b1842b828fc2cbe52e70bc98294c12a61f930b298354c3d961fcb04258347c127e173f67107d6c62ffec6b1062eb26c4187209390617877fc3dae0b9f0aef859fc2dfeda2132bf726c62ffed6b1302bb7ac4173e15df0b3f85bfd1d61c1b18635876ec7181feb18495b09443e55deb1db588217c2fbe157f04ffa3ac6cafe921150286dac61a7eb790eb58c5ffc19ae1ed70eebade438d6308570b2f85cfc147e0d1f049fbaac7b5c2e5e16558e2384790d8ab18bff82f05c9620c390fec824e43bfe1ed7058782e7c2bbe167f0b7f830bc3d5e160d0bae9128ce47a6ca333d197b7bc96317ff6c9887c04169217490fa48205c2eee0bf70b078783c161e1f0f044782804195ab791062e85da419661eb304d987e4c3ca60d53066982f4c14e609f3046582f2c2ba615cb040597a9c2c1a1eb1049185ffc186208313c79b1744a9461e510afb859c43cc21d770f788324412ee567356808b94464a209c5054282e0c3ec617bd429885f943db60d2b0b838561ce8798531861282c9416b21676ec98eb14578620815060a8765c143e0b5f0b6f87b7c17be17df0b0082cb4115ac391062e858343eaa1df305f987fcc10161f9306298794c1aa60bd30f9982f2c166615d30ae5826ccbd4e0c310418bd404103248572b3982f0df8621769047485de417b215a8fe18c32e43f91bc318f11b10c43bfa0bfd0bfe82a8c2d461ea30aeb857fd6f220c5d0b069befb88631e2369e885f743fba0c3d04d18568c11ae09ff0b96ade4418ba15750b06a3f456fa2563311ad97d7c2d7e15d30f29823843d663d67055763f47f7a256335be8c77cc3fe61f930f2985e4c17a615d379e87ef4767a29bd10adaaf68337a30b950af98314c10a617d379e8d7a9df5c1b3d1908d87b4ba7a31eb17f68858443c2217b10fd88335c3bae0c015bc883175d3a217f50fe887b4c3ba61f9306a982f2c3b9685d0e2e8c56d48de585d1992895b7c90ae1e95424082f0bd3a3160d387b87f443c6a1ed30ee995b7c3f260d5304f982f2c3b964e72ff68c5d743d621e2348a8829c42c8a094504d8876c41946160d6c68b73458da1a6d18bec994cb8da308810bc98294c12a61f930b298354c3da61df30f6587f4c10960b150faa87a5446821f030ae182f0c16ea511eee68c2c5446b23d8518c2877cc3fe61f930f298574c48121e65053282f0c3ed208e904f6af383b1a31fff058abdd442b6a4f9b1d668220488861df30ff98202c2d2a1f930f298354c70a20a7304c58574c1366a7510f26a6543eea3171f61a8a2d443f260a736da869d4617b234690f9487d5418820a58eda8c5e8411c2092f05ec87ca414b18b518659877cc3d96451f0faa8320c3c82c9e0e1a8c22042f2608530fc98314c19661df30f65b95442be61f550b4882e54113ac9e0f2a8c77cca4b6741f0faa85c74171673dd05ca665461102169535c694404116a16a9058e9ab6c3ed191518f588788db4a20b0d0b868223410fe157f0ad882ec41146b7910b069263c1032e6510abaa9943cca315b53e0169946117e094d3fc761946178a5090fd28c56d42c1a8e60ed28c55d524a19a518fa688a33d4a35ba336df6a946169a0c2d0edd834ac3e76d251864487bd324a3160d2dd19a0fc8b3dc2518695822ac3b761deb0443830b494d6224cd628c5ffc3bfe1ed705cf8577c2cfe16ff5228791462b6a2d9ed228c58342eba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17070443834ac115608eb0f958de845d020abf0f1f85d75aed23582fc74c7ffde8d209b50bda878fc157ebb690bae87ffdaed2bf69050287a142b0a0bef04b7820353ad1bf698bf091eb42de209eb0ef5834ac115608eb0f958b3fbaed3088569b465da612561f2b0695822ac3db61deb15df6eda63ce208850bf0bcda3d6d309230f9287be442c61762f9b4f8da42ebad369e1348c8450351e3698bae87ffdaad21e850ac282fbd1ad2096eceb4dee05dad332110bc999d74cca98d69913e82034131a5654eab4c7ffdd4d29a6921b885714132208eb067582bac80020d2b0b95822ac1136093b0f9d826ec10361ebb0aed877ec2fca2b19063a82c55ccd217cf5368820348ca60d5511728225417060af4f334c5b542b421e090bc682af50c921fe94328669a744d2b8a8f534c33f544d2b8a90ae2826448002080d35a9928050ca1a2699908b09a62f260a5304a987e4c2ca60d530f6587f2c1096080d67107d1a764420c5d0442a6ea43d82872177d487bc5ff52c0a90ac290dc42b8a2849168c823ac15d60d2b0455824ac137615db17408ac642fc9ffa98fff82fd43c7eff2119087bea63ffeac410b788e00c13d60bf50695831ac3c7e3211282088b9410862a85056882fbb37531fff0f1f87ffd91520abf40d4b06a43ce21ef1605485614132215c52000a16a54b520d2b0495826ec6f4228495df08b46415d62b1904558ae634b5308eb785490dc30b5316d50ad097c04125616ab069587aac3fd616bb04fd825ec3c1226af0f7e82af42f19c1a9d620a1aa303531e2305fab91448ca69ea98ef987fcc3f261e530ec582f2c2b9648572b3982f0c670a1f0322f261aa62daa38031bd08208412560b2b0f95832ac2d560d2b0b95822ac15561eab0b5d85dec13f61687041d822ec2df61deb044385cec12f620650b7887d45b152b8a904e287e3418eae7b104fa6e2a6101a4680ec54c26242ec2440145249604b9153b0290406a02a3e1530cb11bd082b441956426b0555ae92381531fff70e0602a6f70215855d1482c559a5209c50bf2adca5d052b62931346dca6124616d50f388264454de15a1799499cfc6f42092b069587fac3d3616bb04fdb74a3e65309230b6a829ac12d6172b0f558206c13361ebb0bfdb74a63c1226af0bc68778c3df9cd298fff85f3d4da26c630faa82fbc112a0ad15b149eae43fd609fb2999879c42b8a09911b4485f946f420821059587cac1956426b0b95822ac155609f90fd5822ec110e173b063a877d468668088db14c27ac3bd60d2b0455831ac3e5637a110bc8aa1374531fff2d5c834ac11d616bb04fd85a1db85217cf363182fbc15a20cb10558826446f4227112999770a6124616d504e285f95d0520cb10558826446f4208210fc687cac7d522c6d0455877ac110ea9490b787a0a63ffe0ad1047082fbcba460caed814deae43db5d0298b168248c2ffe1fff0ae887c1511921d8905f285d9419ca15e57464b8b242efe1f7f047f833fc15fe1e270bab87d5c181e0a0f054f85a7c19be0adf05df85efc2dce1f89062485bc413d615eb0ef582fac2fd60d2b0b95822ac15561eab0f4d827ec1236095b0ec3859ec2d360a874964ac88418ba1e3f05e085835f4a27b81055fb0725c3921763055e9bcfc3df9e1c98b3e833346ed5c1c98fff85f3c11c217d93b55a9b44d2a60caf3fa98220410620bef3e5182e047ace179121b7832cc3d6617150fc98794c3b1615cb21b9856b417061e1d0534abe0325931fff4b2478b262ffe09490ad385e9c3f4e096706b382d9c2ece0ce7057387b9c13ce15e70ef382f9c170ef8c93581b19243ecdf8c9dbc8831743ece0bc162247a3263ffe178704a48249b11930aa10f5885ffc3ffede490f00824041a0217210650821c418e20b870fc38591c2d8e1dc705138789c1a4e0b27045382a9c2d4e0801049c82e4c3f6af691062ea2d2417821fc6c5a4f252417ea934969a4e82443f8d9349840c85ffc2aea1fc7058aa85242ffe1e3504a69d214fcde08e129778231c105a1e8d106e82c0c3e0615ad197d82acc18a60a0b0fa587cf41469a949855285d8b92931fc70b06a8244103217ff058aa0525429308270adaa92430293094d3a4294bbc1859de498fffbc9242efe0cff0bab8303c153e0cdf05dfb69232c9317b50f1f82afd8c930bc17d28619262f3208d90b7e6e92618b61f38ed24c7ffd54920bc10f1f6a9263ffea0490f1f62926e8ca75dcf924e71241a1a09570bfb8227c2ebe0c7f0ebfb71241782163eee24e81242c7d9c49cc2487f94172e0af70b0f87d7c13be1fdf4224a81243cbda449864485bd388930a0d75586112617821e5efc24c34ac115617bb5b9066127ff120c450f4b87ddc3c3e0c9f0acf8317c163e0bc15024c30342ebaeab0c024c5ded4b11ff898b1685ffde6e20d49066482b242d921ec9060b8585c11ee16f70ffb8243c1a1e170f064782a3c1502086d0b3687e9ce87e0b930fdaa44857b120bf545b8827dc162aff090baebe5c37b13a2097904829dc2fb2bf096f44a96241a56b7214cc487eeca19a75dcd2c4c248c3b7609fb051687bf43bc64262ccc4c2e6d6e420bbb0fdd85cac1556165b05fd827f43dfa0c5d049e9828ced56a6715e7877a26124616d50adea7c24127a53053051826f42f461de30516876ec17760d2b0b9585dac12761f3b057d8281c16d6081b0b2d831d5f6121e714844821642afa094d6444855dc3b2208c50b48857243c1216a11c6d85ecc3f6608730fc98314c2ca60bd304b98274c15661f732f53b3e441ad1c889853c82a143b0a09d1046187bd321131e7704be877ddfe1209f6c044c77843c11ff098adaab1c37e13177b410487deb3e1309235d84b0c25ce120d2b0edd828b42c1217e3720479c26124617070bb187f15f613773319706ec261a9a1e7d0b3e830b43cee1dbb0fdd834ac15561e5b057d82fec6ddaccf0e184c248dea1217630b8382a1c1a561eab04d585fac1242c1b0fa84c248d42120d2b06b58296c3b7609fb0516857f4171a09e3062e856443cf2) (ReplayFast.packedGroup 6 0x313d062985b2c3c8587b984a699f7bf77317ff0f468282410120b8d0b048837418223d6104818320c14d626090695b31c42edd83b98bff83174feda59137c4c833b5b37209bf04a6952cc105a7ab90b6a876ac18d63d61060899cfc171a0ba0ecdcc56d49dca0d54f4dcc5ffc167e0c850b06ac6e3e37317ff50dc6c6e62ffe328d04dfafae5437309850b4285dbd8d721feedf5cffac463d696b9062e9fdb419dab6b90ae091f7b6d732a4719c29e7932d7325f12573a9ae6dd4a17bae35cc5834bbfa27910ec585e2c10961f930b298354c3da61fd304a98d26cd34d92b9f6b489473c573162d0491bb2e41406160355286f2e63e9edcb9e814a05656531ecb98bff8330dee7215a70bd387e9c12ce0b670bb387b9c2bce1de705c3b3ce4d11298b98edd85eec3f760d2b045582aac12560c7b0b8d82fec79a215fd4b8087b04c0460ba70fb3832142c1a499ee79cc219da052bfd8fb9cc2d34185a1dbb05dd85eec3f760d2b0b95822ac1556092b04f587f6c12761f3b057d82eac2e360b7b0f3582fed2c72ee39749c85745bfb2d0290642821dc1a8e174f04a78785c3b1e1fb70bc7a6944189e084f0b069057c3d82349b316b9ae73d273162d0bffa78e42e1e0a810436859b4106e0bdd04fe87d44a6662065173485d84e8c99e399889a40e3dc73162d0f0a834543f1ed0290f9b87d442de996398b16bbf65f4721e15068aa9123f473162d461c8352419920ac90b238305c11ee16f70ffb8243c191e083724ed82ba4190a0c5d0f60827dc2c1a6bdf230f94ccc3bed8c398bffa694463d6431f0608877fc114e1ed7058782e7c2bbe16ff04df876dc9eee48f10af483174167e160d35ce640e765320c36f01cc248c2daa2ca8e01cc5ffc169edfd95fecf7e656531dfd98bffb40a4169defd98b1083224c865cfd98516830b43d1ae3d9049185b54169a16f104f5857ac1a56172b0f6d85aec13f616fb06a6b1484109a1efd0bf1a85642fc9e3d9850287a142b0a16ef5fcc821bb7bb31dbb0695827ac2de21f6106af8797c2ebac2d8daecc79c43de2aed90f2fbc764140a175d1bee87eec15561e6b060885684139e080d63907c76703b208eb0575834ac115617070bdd929ab03b339890b5887eec2fe20aab0f35830435db31ec10f2f8221505b21e850ac287e142dde086f0baeb0b641abe9ad9193e828b335b317bb0fdd822ac15560b7b05fd82f7413fa097d059782034ba45c2d98adaa35a305b393590edd82eec3f76087b069585cac15561eab0bd58226c19b6163b0b838206c2c36099b05fd82f6c2eba080d0491a6d65feb2174d0bb1823842d6a0b2f0f7e82f64157a5e7304e77fd6612461eb50470859f43bc21fe90bb182e343f8a1e090bf282244132216a50494821bc2af2159957b08273b36b30923301982f142b4215e10bf283294a8c61762c9acc28b4185a1e8d040485824171a0b1576ac834ad6e41ed598491823ac3db609fb065885f942f4217910f8985d8c3e0e172b0b7da85643dfa8049049e8206454820d5f0568856d42dde20eb0fc99140342b316b50f6c855f302b3162d049185ffdbf321dfd06018280c3c061e6304b185a9c134e1dd70beb8223c10be17df0abf827fc2f5a0c6d0fd182ffc17cebee905c987834162a82591406b902453820c2cc12cc79c4533a0a2d061687a3410120a09193585824110aa0591df18de8412560d2b052d875ec3c0e16790611823bc17ba0c830bae8203413fa20dd7c4c8a3a42d6a1dbed02cc7a142b0a0c1f0477afe662eba227cefccc2a842ffeeb9904f28e4041726170705438275c2f3e1e7f0af3834ac3d56662318c485fac6d123462f5ccc5ffd0732cd9906228565c2f3e0d670f068fc4c7de60b050bd760e6616ae089f05739ef643c1a633305028c44b9b3317ff4f4c8569c2f4e096705b38339c3dce15e70ef382e1d7dd2b791062eaa663d33316d52b356a666101a81990442be265c33208e748ccdf16c8ca5e199952087eeca19a52eec0ccc319c2fb208852f3977a67a692e720cf4cc5ffc3c1af69904cbba98413adf6998bffafba5fd6237a1454c85bfd55320a05562087a142b0a176f0bae8a573553332e917448aa2315333f1304428e54b653317ff0feb876dc2d6e0b370f9b85edc2e6e0bb7069b85f9c136e0ab7062387f9c174e084705c9afba43f6ab791062e903dd7131f899cf548788b7133cb190442a8264101af4190ad083045e1330c6b0f35834ac15561fbb5b9068266101a59137a0c85bc413d615eb0ef5834ac2e5608ab0635876ec13f608bb0b7d82cecce7e29792289833043e820c756290827d4e8ca1efce58cc58b417ea5913710c8281416ca08e50fe1bd0659c3216f104f5857ac3bd60beb069585cac11560aab0635835ac3d360a5b05ad827ec3ff61fab04ad87cac10b6167b0b4d83044ce7e297936ec876043fd21f4117468564411da766b0b4e82af43d3285810ac1bf1039c3309230ad0b6fa418220d2b0535879ac12d60c7b0b838561c2e560aab0f55bbfa413361fbb0bfd820b44d5e0b8d1bb585d8bc433abe90442bd0642b420c1106359c5341a561f9b063d85c1ddfd2b418fa0cf1c84146db4198b168248c2b420bc50608829ac3cd6096b0b9582aac3d56099b0b2d8201c3bb61fbb0bfd89abc2fca082d60f487bf4171a08090f1b82fb4f6921762f7f4c7b342c5a092306a685d8de64217c50ad082af584e20c110476825ac696a766aedf4c31ac182215a179906afa6124616f104f5877ac17d617eb2b69834ac11560aab0f5587a6c3b761d7b04fd85a1c2cf6169b0543822150bd21ecd06a685d8de64217c51636617a61246082d1bc28f5841aca1de30f7e9d9ac3db20bdd0ff4858dc5d1a0bd92f39828db83d31575233e607a63c92094905d36fba6116eaee90fb367ba6731230f505586bba62ffe4dd95b7482cfbedd3315305166dba6172633b9068f87cfd78c1a6e98bff87ffc2efe08ff067f82bfc3c4e09270bab87d5c181e0a9f0b4f8337c15be0bbf0bdf85b9c3d6e16497c74827947202)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31eb5d12cc204f64a162d049188044ba42082d0f74835341a521763050eb79e3444b15fd04feadd1527020b81044077096fbb6659f44127b09616221711056b82dc5504a1fe705c2858847d621f31047585bac1a560aab063d87c6c79a2ec80d412c5744190adf84c412c55d5b989f025862e8f3443dba71432aec9dae4b2264bd8c012eff157a8a0d3edfe2c7ffc1542cfc50fabb4d1418adcfc58abaa9f131f8b82c5062e87b74e28655d92d04932134f8b17ff0fffa6f1415be1ddf51a28797b378b17ff0fffb8f14141e170f0fd387ed41292d94504fb78f163ffe0cc34ee2b4d142efed604dee2c5bc4e602167acee2c7ffd738a09e51c8085c1c110e0d2b04558346c3e56167b5f3c82e4df38bfd850b736e7162ffe23b9058fbc7142bce094926ecb8de3e38b163f0fb3825249bb29379049fbcb1418ba3cd10f6e9c50c18f6167b04bd834ac11561eab0635877ac2d560c111840b6b15ccf255d905a692f63b58b09850b42831bc3ddebcc53b008573be58bdcc504c285a1418de1eef4162af3142b9d82c5ddc0ac28463d5bcc58462b6603b98b162d049191f6dec0af045218f9f76c127a09fd79a2add14d82e26c506089145ddcf2c6795bc08262418121ef10626835343eea08f506958db1527020cdb057d85c1c184a1ed90460a85642ec616a50f0e876b4a1edb74598f58308412560b2b0f9585aac1a56172b045587aac2d761fab0443825edda42eac0f9a2f7485fd6231eae9a2c5ffd468a16ff6b0268d17ea8a1ee76b0260d17a0520866fea2f40a4ba05bd458bff87ffc3dfe1f7f7aa28279b9a8b2791293c635163ffe8384faa2c25243f6ad944eaa2c7f146af9954584c285a142ccec6b90f33615163ffe177f0fda87b9bb28b1e230bff87ffdbf0a0aad0bee87f74107a0c3d0b9382b5c121e159f04ef831fc2dfe09ff0bbf87b9c12720b935fc2825a4dd4e160d49bc85afc2b6ada450472826142d0ae204ed22d0c7cfbb6f0454e2287b0469360c110bc98214c2d4217a10fc98314c1816090b041a831542e699c45849182c55dbf2bda1041a85f5418ba16a10f46827f41822082d05898c7ac18420b4d0f958bc45a08a08ab0fe28cffbe08b0c6b3def8be23a08b0c1118f58308412566d21069587b64c025bf85e8148253bbf0b17ff0fffa461413ca1de51c8085c1c110e0d2b04558346c3e56167b4dc2a2e1415be0b930eef66e162ffe1fff05ff82e4c15fd8b858fffb7614172609270fab8283c2dcefd8541c2f40a43c9dfd8598f59d7245de1dd858bff877fc194e09d70b878579dbfb231eb174085834137ef9856182831745de1f9859a4d85e4c14a609530fc98594c1aa61ecb0fe58212c4f224046c8c2c5ffc3ffeae8505ff8777c3dfe08ff0af3b7f642c72e378d742eda15a052174f0b06b58136d0b09690f1c85835690a16854842a1a163c461fff6b02877f417fa17fd040182f5c191e1d7f0aff833fc103e73475e4285704efb60c5d302b6f216d74e6fbeee42c5e4c12a61f9306a987b2c10962791231a6d21612461fff784282bc41a8a0b4504e38565c19ee091f0b4f8767c14be79df0f608db13e10bd0850ef3b5813a10be0854842c7f7dac09e085ed82831743dbabb057e82a7c1416fe5f04cf82e8c151c0a1fff7382857fc3efe28e136c39ef7c13f5e705b8a18f344bb3e55d92d0491c13760b1ea76b0276c1615421fff498282d5c101e17bf053f82dfc863e7bd8c982e3815060aa30585ebb5813860b6bdf230f60c177a0afd058647b58137a0b162d0491ac885ec0a47db0b1e824f526f27ddb218f9057c13fa1ec11a4d856f45f1226c56e909b05c182217a1773c9145c189a09890589b19e43de20c095a38834ad270217e5066d85c1c1ac20c253e6b85a931c0b1dfd6b027d8163bd67adb12f87581708f2279121cf96acc6936683f04407e8166936179305298254c3f26165306a9877cc3e161ecb0fe58212ce88de2058abaabde57ef2eff90635829ac3cd6096b069585cac15561eab0495831ec2e0e0b6b0fdd85fec63d63cd15920857f4127a8805423c89e45f132e8f8c402c788c187a16bf76fc856d4162a08350bea85a843d1a082d05a6876445861eff98f11ba7e43fba0c3d0b5f835bc2fde15b572fc82c55dbf208350bea85a843d1a0c1118f58308412561f2b0b55834ac11561eab0edd827ec110e097b0416827f449360b4d36907b7e618160a0b0fc98314c2f260bd304e98d26debc1e5f9862e82c542d220c835ed09225c693608511b847a7e6124694f9062e9c50c79a21edd2c898304418f60a7b0b3d825ec2f4216a1069585cac11561eab0edd87fec2d0e1fab0ef58221c2d561d83184085bc42bc21ef10504856841702082d26319b5ec189a0d4d1a4d85d8c2f26b4710ff187e4c13de49df0f17824f42f6615b5046282c548b321dd93e828326329f30b15423c89e45f13298f90f609b6fc2b6a0cd4cc7ceee05d1f3c8f9341f9441b91f3349b0bc98294c666a1f930b29827bc3e161ecb0fe5856d48f0dbf79863f832fc3cdec6b90ef76bde61246094d49bc85a343ee216633dec97c143b761fbb069582aac2ed61f3b050382fec13fa0ab5063e82d84118609d10efa64de6ce1e9c40f1bcc5ffc3bfe08a7065387b5c13ae0b0f0b8782e7c2f3e15df0b3f879fc2dfe15e7601c825a4d9ce1db774dc82fd56cf20a0504c285dbd7cf2f1b904df82534a966082d0f46855d4162a8479064189e4441b9be798bff82cfbbcf30c1d0ff1679e62c1217e4f73cf99e41a56092b535cb59e41059b6798642b89e3acf30c1105049c003ccf31dbb593c820b38cf30c6b068d87b6c182209e904c4823042de26d210604833642fc9b279b1ae8f5843d123f80f13cc5ffc2aea0b3f058aa11e44f22a4790f608c7acd7be4a6f04959187c3d1a0d2b04df876eca33da479c1dc897c5a0f184798ec585e2c10961f930b298354c3da61fd304a997a9c6936fae0e83cc5ffcb226f8990b7887bc5f77287b904df856d4e93ad9b9293c9cf443c5a1f03042988b94548e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0d5f12a85eddc4ca1f3ec86af8de5932a0a3f0fe387bdc1a3e08570b9f8597c18ae163f058f827dcd9cef155045b75d563ffe0cff057f8789c2eae1f5706078283c153e169f066f82efc2f7e16e73673bc5543d6dd3558fff8279472029b850b838221c1a5608ab068d87cac2cf6f5550fab8283df389f5558bff82e4c3bfe08a70f6b8275c161e170f05cf85e7c2bbe167f0f3f8579cd9ce1db778aac32159f89b1558bff82fd508aa9c55772a85604128e170f054787e9c1726dc54f72ac5ffdf4aa0bff06538275c2f3e1ddf0f3f8579cd9ce1db70b06af9e3f4ab0b934d2a820343cbd9a558550aff841246dc550f318258c2faee255050685edbc4ab0b850b10bbf64622632e97b7485bc3b8abc9957cca671563ffe0aff049387d5c141e169f056f85efc2dce6ce70f5b85834477184558fffab655d0aa8d454c2ae9ba43c9de855c02a82e4dc0aa17c70fcb8247c11bedf950bb378157b972086705a3b765300ab17ff05ff8777d8071df958b16b76543fca1e15048a8771c172e0af70b0f87d7c13be1fdf041f85a043f5a0a6d0fc7b40a43e6eb5d90f2fb3f643b760d2b04f585bc5c02aa395850287a142b0a16ef5eec821bbbb2bdcb90fa7b26550b29ad958bff87ffc2b020947050785c3c151e1fa705c9b265413ed8595ee5c8213bf32b0b1f0b1f8315c13ee6ce70506822db932b1eb10f11b4a5414e20c450522879142d2e0997047b8287c113e1f9f474a9b39ded2a160d069b63a57b9721d8efb4adb39cdd4e0d370642a4de5752a66db708aa8c551049ba9584c282ebc2aea6fe70b4897e5c3d7208753dba82dcba52bbe15040a83054142a16150ae38765c2f2e16f70f0f82d7c2ebe16df05efa445412d26ce737539115c190a160d49bc8257c2b6aab1504c285a143f5e0aef538a83175058a1ecf0462b7c5410a20b893d0185a45d82a088aef8ade80c2d221f0b064587e4c2ca60bd30b198a604bd4e1ea1358b69c563c460d550ef987fcc3f261e5305e58572cf27dab15beed90c7d1f8a1ecf336db84557a2adcc5518ac2d3479a271432c00b99e37a2bc51523ed827f4127a15bd6a8a85f543d1a098904167545618161f930f0585e842e69c5158f11831743dba714306aa957643be677c50bd087e4c2e7a7a1905e59f6ab222bdcb90bc77845612d28825062e87b74e2865d3adf0ac7ac5182a0b010508858443c22091106888305c3d2e0957660a825a4d9ce6ea70bf385834190a93793cbd87b05842a238913629145c3ce28825062e87b74ba75c21584c28225cf4065f97044585e95d82b0c5304e985f43982bdcb90f0b630562c5af2e506a483324159216470b0b833dc3fee080f04878323c10da166d0406b5b9410eed029041bb4f943d82c014f00ac24243ce2e2b8e00ac330c110a175d57f2877ddc8a2f89923296bf9612468be51520876ec2f760d2b045585c1c16f60bdd0afe827f42cfa097d0bb1879dc157a0bd9577262f9617f60aab0fdd8a903a7cbede504fd82fec2ff60d2b055587aac13d61fbb04b5aab93dbcb0cc3044285d75edca0bdd0afe827f5a3ca1df70f06b7485e1321dbb0608834ac13d6b1e50f428561416ee92b90abb6c796b6ea35d0e8f2c248c2cfa097d0f3b82f6454821dbb069585c1c2ec60abd5772d79cc14edcee5ee428c844ba45f6e58ebdbeb9416f5d6e5c57282e142c420ae9068d85c6df5cb0d2b0455827ac2cd617bb5572c30443c1a28c0c572f8994106df2e58f58a59942e4208a10650831c43f0e16c705138349c154ed66504b49b39cdd4e58570b06832153cca08e504c285a14198ebf6538a18c7ad058a092b0f9585aac1a5608ab0f55827ec110e097b0afe827f4127a15bd124da22037ecbb3655dc0a710536ca09fb0afd877ec17f60d2b0b95822ac1556092b0b838586c3d0e171b0fddae89336cb15fd04fe824f42b7a888106b0a4e0366cb0923062e8f3443dba670f063d859ec12f608270695822ac3d5615b50635876ec3ff616870ef58221c2d560c1118408231c2aea1d83058a8320c41ba1e8d0416826241a9a16f10bb1856843fc61747049e823143bb21f192ef4820d33ccb5d9f5b32a209418ba1edd2aec910136ccb7143441275997b9720d46cb32e8995b972094f0fdb8293c2c9e0b8f048ba499594ca0a053f597299764ca1e0d78ec8e00b64cb37a10f06bfac324cb90397132c32155d09a26584b4aea94169217490fa482324142e1f7705fb85fdc3e1e6ce7375387f5c2c1a0c8549bcb9e9418ba3cd10f6e9c50c18f6167b04bd834ac11561eab0635877ac2d560c11184085a842f4216774bd2826142d0a09770ebb828956f4a7601063b6de963bb208c513ac65e96abb24038f3d2e0b1418eedda54412826142d0a09770ebb82315634a31eb049587cac2d560d2b045587aac13f6088704bd857f5734a09fceed2c31ac12d6f045069587aac130a1685063d85c1c2ff609770ebb857f413fa08c55cd2c24f42b7a249b0b3b87764144a0b19164885963634b0c110b50a2094130a168504bb875dc118a96a5064185ae416e608f30fc98354c1a16168b043a9e80b2d4b16430f2882be419e61f930b489dc5b754b080d7952af2942b2e0c9f1111b4c94166df2a5868682d5c18fe7bd9218f82814170a1685434285adb794b1eb10f11bbc942e1a1f0d04468355c3f7e097f382b8321526f208bf0adaafc95058ac8a52d7da2294170215bd5cc0722963d82fa04c452d3e6cb5f61695069a8782c12161f930629877cc1716cd44df92c3175e04a4a0326437bc97d84a6ea73673b349418ba3cd138a199c3c18f60a7b04bd834ac2e561eab063587eac2d5630815992a4c95a64a0bb6d992c26dda64b0c856ca264c96b226f0250af08281411ca09850b42855d5dff20b811a55824db9a4b82c56e128281411ca09850b42bd514176e09b7049bb72153882ee250edd82eec2f761fbb069585cac11560aab049585eac2c36171b05fd8c7ac61027dfd36ec8ca6bdc4ba22504fd857ec3bf60d2b0b95822ac125617070b0d87a1c2e36) (ReplayFast.packedGroup 6 0x170f05cf85e7c2bbe16ff7746876dc170aa48d05a77ba37e372dfd8d746c5ffc3bbed7b50bb37da362ffef28d0ad385e9c3f4e096706b382d9c19ce0ae70f738279c2bce1de705c3bec35ff69f28d8bffb5ed42e1e179f0f7fa6dd3451b17ff05ffb5ed417cdfc8d8af38779c170effb4ce46c346c3db609e90bf287d0419b26d20da46c5ffd491a1e051b6987fbb491bd9757b5a877942dca9b74dc46c5ffc2b4e17a70fd38259c1ace0b670bb38339c15ce1ee704f38579c3bce0be705c382e4df61a0a050b7282e143d0a158559da9740c3cce166704da9ac0d7dd2175d46b47ec37e61af6b516d8820e4110a0a6763baa5ec50ae9f30d84da9ac0c3b6a1f67040682c5542ea2db10433affd43ce2c20d6c8687b04c046092b0695823ac1962089104c88599c2e0a0c830aba946a519e9d90d849182ac411d60ceb057585bacd82a0d2b0b95822ac1556092b066d831ec2e0e0bab040d87dec2bb617bb0efd87c6c79a215e947dab68343f9ae20d0ff8876042fca1f131bcc768362c5a09230b6a89e84171a16090bf285c4c2dfa0c1d04de78836124609cd67da708373fea258d0b168248c12560b2b0f9585aac1a56172b045587aac11d60d1b0f6d876ec13f60adb0443825ec2d623cd1040487fc413d21fcd0bf287c4c2bf216a50bb185ea415b2800d8476822f42df9bff5e3fabbfd53feb1ec16f7a7bfd63ea216f104f5877ac1a5608ab068d87cac2cf63cd15a3a71fd7e7ea0ab1047585bac1a560aab0495831ec3e363cd117787cfd612466023049582cac3e560cab0b55834ac2e5608ab055587aac1ad608eb0f6d85aec3b7609fb045d85bec3bd608870b9d825ec196216f1063a8f3441722c1f50bf2a5da42b120aa50fe685d8c3bc69c810b7e707d61246e0390ee28d7043f99def58518addd4136a6b030fb382034162aa17516d88219cc046092b059587cac19560d2b0b95822ac15561edb0b5d876ec2d0e08bb0ef58221c2e760c754e7a85bc4151216896dda85f9339eb1e71667a83415b6e9ccf5da7aa33d64f22f899066a6d3d612461d8b0bc587e4c2ca61df30f6587f2c16aa4857044a82b443ccee0f50fe682bd42c1227a1068985f93c1eb1e230491827341a9a17630fb187f141746f7b5042182af4138609030ff16ddd7ed6a2db1041c8221414cec7758fb3820342ebacee56dbac2b443ccd9b758bffb5ed43bfe08a70f6b82c3c173e15df0b3f879fc2dfed87554ba8b6c4110ad97556babfac46f41ad75c2ba8ba2412561f2b0695822ac11d61dbb0ef5a7ba4185985758558823adf0920aeaecbadac0c9bb2080d60ba6a5d62ffeb3b5358182ed49bb2080d40bab85d6169ea1758442b05d62eba9bb4c0bac58b412d21621493a879c574ea092b0695823ac1a361edb0b5882ac43fe217e50fa09b48419b2e074dd3acb3fc2dd60aab0f8d8bbc42c5a0c5d3fb687fb48a21d275f63a858b324eb162d6a3a899c42de209eb0695823ac1a360ab1763aed1d418ba7f6d0ff69c10415d1b475b820827a3a8eb092b0f95834ac115608eb0ef582ac4191216f0ec3ac5ffc3b6edfd906428283412d2163967e26c1d62ffe09d76bda8769bc0eb09e90574831743fda7f6cffdac2e9d068a0c8504b4878e5bfc28024e7daf55143c118fb58b6a87683ef6b1dab0ff5ba663af6b09390fdaaced3cf6b443f3cedaced38f6b1fff3ced8249bf76b1f9b0f2d93d0bb76be0390fe666ed7f1329198f5dac5ffc3ffe1eff0fbf87ed413cdb3b58b168248c2ffe1fff7b5a879b412da0d6d0bee8358c16c60b270f938335c2dae1e0f04cf87b7c10fe1eff0aff87dfc13ce0b9304a48a38413f617fb069587aac1256096b575a8353da05215b71bd0a2a6418220bf5258b822141a7e175d6f4c6bad6d9ce15b7446a834fbed6b1fff7a5a82f95d192b2b5057f87d5c141e169f056f85efc2dcea33559109d7243f120c495ee26cad62ffe09490f24a07a42b4e17a704b382d9c19ce15e70ef382e1c3ece160d0642a8d13e96bb1554c9aa8cd58a6ad535469a82e4d416ae8b5067b8247db9720b8ef45afc2d5a16a1f977f9a85d9be16b16177f9a87e9ba16bdcb9679c8245dfe69a0b584078237db972164eff9af8cd53e6a15815c9a67cd62c5ab9350ff287854122a1dc705cb82bdc2c3e1f5f04ef87f7c2d021fad053687e3c3cbef3350f06ad76443a2cfd8f99ac79c43c1ae01551cab3f63c66bad35619a68cd71a8a9534e19af14d5aa6a8d35481c82e4da0521f8f5c9a6b4d610eed029041b634d63d0209816e5c82d1baa6b17ff529a654d63ffe0a0f4c2a694d62e1e8054e29ac58b416da176d5e5c6e4d7932a09f742ca664d62c5a17ff0fff825a5f06a1fe50fb68771c2f8e0b970fcb82bdc2c3e091f0faf8237c15be1ddf0fef820fc2d020a6d0bb382e4d486ae4350b10af0d5686a1e0d2dbabc7648c6616f104148271413d615eb069585cac1a361edb048d82ba42fca0cd90f346f0d6b6ea94350b78827ac1a560d6b04758783447fdb4358f0682b44c86594358f06bc763c86bf1550f9b690d6140a0b85401287cdbf06b0aa10bffb4d55aeaa9cd50ad38769c2f4e1fa704b38359c16ce0ce7057387b9c2bce1de705f382e1c3ecefcd5416aa6b54c0469bd5062e8f34418f6167b4c5c834ac115608eb0ef58783534219bd5feea982442bfac3d506958346c3b7697010b3d822ac110ec2d4e1eac5c1d3172c2d4feeac58b43b5ac6d50695831ec15f617075aeaa62e523a9b5d58afd877ec2ff6172b045587aac16d60aeb0b8d825ac13d215e905148760415820ab10f98885e4172191d5849185b542bfa09fd3a17a5c04117a249b0abe82c6c2e360b130b8985cac1156082d0f5d8576d3cf2084ce36ac58b41a3609fb0af4830742bf99ad5849587cac2d560d2b045587aac3b7609fb0443825ec79a2c2d58f06aadc305ab88d505d37f356140a0b85574282e9b39ab162d049185ffd21aa176d0f318258c2d4e1dd70beb8223c10be17df0abf827fc17fef0d50f9fa23543c1a17b6c46ac5745c4c9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9fcd4b9683174eb921edd063d957641a560d1b228865cb7f65a39010b83834ac1a36dfccfd96f4535d49aa62d38aa8b315899a731d4c96879c4bce2162d0491b45342c6226810ec0827a41ac20d1b0b8d834ac115617ab0fcd8796c18f60afb7dda877ec2e72abb10f9287d0ce8ca800d0bb1664b7a29a16f10ba885c945812162d0491b45341a36171b0695822ac3f361e5b063d82bedf76a1dfb0b9c821a43b5217f904769d1942e8624510b7e698b7885adfcd068d82c6c2e361f1b069585cac11560aab04f58336c12761f3b04dd82dac2bb616eb7216b45343ce21d810491b453419a21f3111488ac641ac27f11068985a93c85b16f10fa88ff23885bd14d401682645a05a15e904f4828a4c6821d81069582b0411d61f30e816f45343e360aab0b75896343e61802de8a6b7f35109a0d1aefe6f45345de19fcd8b168248c3ffe16d568a6824ac16561f2b0b55834ac2e5608ab0f558346c3db6177b04fd82b6c2df6088704bd8e40479a215e904f4b7b3417dedc8572e6825bc14520829047685ea4173a16fd2982826f42fca17a30f4485a93cb9b15750f1182c541906277f538a89e443b16178b0fc587e4c2ca61e530f8587b2c3f96170b242b821d41386167504218e4c3bd9b162d049187ffda29a5b1d0434876a412de08ed067683074185216fd0abe8204c2f461f25379093c43d59b1fff68a6834142e0a0bef04b79c554598aeccd049585aac1a561eab068d825ec79a25b1cf666f4535899a0c5d3ae487b7418f655d906958346c75020ae8e266f4534e63a5b1d1c8082c6c2e36172b04558206c2cb615db7fa6857145c3e09910bf287825d6d21f30ffa6f4534e001bf4d8bff87ffc3bfe08a70f6b82c3c173e15df0b3f823fc9bb2db4d0f06ba5338e9b17ff70ba61d362ffe170f6bda87e9bb69b17ff68a6ba93413ca1de51c8082e4d676a17070443877fc114e1ed7058785c3c173e179f0aef859fc2dfe1eff0af3834ac11564dd904758346c3e56e94d1bd0929441562b48d693a82d3bd29b17ff0edbbf514190a160d04b4a0093a29b1fff574682b7bc29b17ff6726a8a3412921e493a818569c2f4e096705b3bf2339c9b1fff067f82bfc3c4e1757060782a7c19be0bbf0b73a8cd44772164904b4bee33d49b17ff0fffb8e342efe1f7f047f833fc15fe1e27049385d5c3eae0c0f050782a7c2d3e0cdf056f82efc2f7e16e73e1fa8cd44772b3b504b485ed4157eeb8d7dc685885ff1ad4757826823ad109b0d2b24007c1361562c04d5a3a8346c1a5609eb334070136eb9250010b3d7fe363ce2af8d062e9d7243dba97a4d7c6f9e341a56092b167f85bac15561f1b177879e3611d616b1055887fc53919fb8d8fff87adc190a160d40127ae363ffe0a0505c285a14130a1eb705f7b1ae412dde38df3daac1d5451aae8d7b46828142dcab3b575da9d40cd606e98d0ad385e9c12ce0b670f738779c170e1f674cc682e9d2a8afd44ccc6c57457119e98d8bffb5ed49bb21dff045387b5c161e) (ReplayFast.packedGroup 3 0xa6ad519a6ceb63ffe94ad04b482e159b5a0cff0f1385d5c181e0a9f066f82efd004a1eb6e6d6c5ffcd606750374d693765af6a1dff045387b5c161e0b9f0aef85bfddd1a1db6f4d6e52b42b4e17a704b382d9c3bce0b87401282e9bc35b17ff0fffa52b5195a86ad0ad385e9c12ce0b67067385b9c2bce1de705c3acad5b69a1e0d7fda69ab7fa8a1e0d481c61ab62ffe94ad4656b72b5466ab2b535819d40c9bb2d7b56da6877fc114e1ed7058782e7c2bbe16ff05fab1d33b95b94ad5a56a32b412d2e14d5256632b63ffeb0750fab6d2b63ffe874d0507652b63ffea28d057f692b63ffebf4d42a2b5ed42f6a0cff0f1385d5c181e0a9f0b4f8337c177e17bf0f1f82afdf71a16210406b4535d59a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15e50ef28b6c4f87eea4d04b4b40a5e22217ff73d6857943bca2db13e1fba93412d2d0296bda92fb3cf5bb4ad59da826d5d76ac7b570d6828143dca09e5752682fd5675a) (ReplayFast.packedGroup 0 0x1cf5a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b49 : f 49 = true) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 65, 77, 85, 99, 121, 131, 132, 143, 155, 193, 200, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 99 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h16, h65, h77, h85, h99, h121, h131, h132, h143, h155, h193, h200, h212, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : assign p 49 = true := by
    rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b1 b2 b8 b32 b38 b42 b49 b60 b65 b66 b71 b77 b96 b100 b106 b107


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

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

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L2Data.last (assign p) (Packed313Bank.L2Data.link m extraU0 extraU1 extraU2 extraU3)
  have b49 : assign p 49 = false := by
    rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L2Data.block (assign p) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main Packed313Bank.L0Proof Packed313Bank.L1Proof) Packed313Bank.L2Proof)

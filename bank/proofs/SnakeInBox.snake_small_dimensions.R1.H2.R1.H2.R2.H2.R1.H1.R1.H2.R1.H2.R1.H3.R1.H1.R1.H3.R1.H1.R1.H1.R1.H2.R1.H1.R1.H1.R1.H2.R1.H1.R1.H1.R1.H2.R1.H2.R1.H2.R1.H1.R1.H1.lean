import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(3,false,true),(26,true,true),(0,true,true),(47,true,false),(7,true,false),(41,true,false),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,false,false),(26,true,true),(0,true,true),(47,true,false),(7,true,false),(41,true,false),(12,false,true),(31,true,true),(6,false,false),(59,true,true),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 114908697043081) (.fork (leaf 120900256599719085723467916) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367))) (.fork (leaf 48930482233365) (.fork (leaf 48929945329673) (leaf 48930482233353))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 119309428007049))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 125905692598437)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128105521160329)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304812884133))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783057)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987297813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127008023060679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57730333745223) (leaf 57730333745221))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717)))))) (.fork (.fork (.fork (.fork (leaf 51132727140365) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 1695823) (.fork (leaf 61028331806795) (leaf 44535523139599))))) (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 123709622395033) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601313436)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057660081)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 69827243728959))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4210959)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4424125)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 548923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 116562057658446) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 122109330011298504329281668) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 118209782145159) (leaf 119309428007063)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 14698127515)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 99517413531813) (.fork (leaf 126945623585576176900653188) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 130304812884139)) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 105015105904807)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 134702322573477) (leaf 132386453874649108426571926))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 118210990497927) (leaf 127008023044231)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 57729796874309) (leaf 48933166948361))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 139639713815582235803828366)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 66526426882121))) (.fork (leaf 119311441764553) (.fork (leaf 69825364353055) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 125909316706469) (leaf 135805190037703))) (.fork (leaf 127008828350631) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 148706731317236538923385004) (leaf 149311710749391465442230478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 68727732019293)) (.fork (leaf 139105067245757) (.fork (leaf 140204578889951) (leaf 141303956119745)))) (.fork (.fork (leaf 4309253) (.fork (leaf 4260111) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276581) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4473253) (leaf 4456873))) (.fork (leaf 4506025) (.fork (leaf 4489645) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4473301) (leaf 4440541))) (.fork (leaf 4506083) (.fork (leaf 4456951) (leaf 4456953)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 14227767315))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080078900))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)), ⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)), ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 43] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 34 0 1 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩, ⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 3 1 3 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩, ⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 3 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩, ⟨(m.bitC 27 1 0 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨(m.bitC 58 1 2 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩, ⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 25 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩, ⟨(m.pairC 21 0 44 1 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩, ⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 9] (by decide)), ⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 17 1 2 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 22 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1c5c0c5d022e8217001743f3b07ce03ce86e741738073b8767036740b3a199c099d806707a741d3a069c1a9de0a9c029d0e4e832701276089c009d0f8e83c701c770d8e058e80c743a381a3b028e048e804743c381c3be061c1a1d050e808707074183b020e040e800743fd81fdb81fb06fb417da03ec1ded837b017b433da09ec01ede1eec0eed037686bb02bb602ec1ced0676813b023b700760fb683db40ed836db05b601b6875b41ad80adbf04b600b6879b41cd80cda1a6d829b009b438da0c6c046dc10d800da1fad07d603d6c3758175a03ad0ed606d6f02d60cd6826b403583d5b0756035686ab41558055b872b032b4095a08ac00ad87cb03cb40e5a1b2c0b2df01960e96834b40a58125a012d878b038b40c5a1a2c0a2dc0458385a0c2d02160416c00583f9a0fcd03e60de6f05e601e6877341b980b9b0ce604e6807343d981d9b81b306b34159a02cc1ccd833301334119a00cc1f4dfc1e980e9a1b4d05a601a6875360d4c054d04a680530793707260326869341498049b0e260626811341098009bc3f181f1a078d0dc605c6c07183b1a0d8d02c60cc6e098c018d0f4683a301a361a8c0a8d0146872303237c0918111a008d0f86078681c361b0c0b0d018687430343702860486804343c181c1b03060d06828340418381bc1818081a080d00060ffac1fe80fea1bf505fa01fae1df40df502fa867d027d601f41ef5077a81bd06bd7e0af402f50e7a833d013d411eb007a0fba83dd40ee836eb82dd00dd43aea0d740575825d005d43cea0e740675e1a740a75013a871d031d604740875003a87ed03ed703da0dda82ed407683b6b06da02da866d41368036be1eb40eb5035a86ad02ad4056b0e5a065a812d41168016b87cd03cd40e6a1b340b3580cd074d41a6a05340935e01341e35071a818d068d60a3402350e1a830d010d7041a001a87f541fa80fab0dea05ea80f543ba81babfc0ba833aa09d500ea0f6a83b5606d41ad5056a80b507357066a026a8235401a83eab07aa03aa86d5416a806abc3aa81aaa055504aa00aac3ca81caa06550d2a052ae02541c55062a81150215600541f9507ca81e506e57c1728072a1d9506ca02ca86656099401950f4a83a501a570d4a054a80a543928192b024a044a802543e281e2bc0e28362a0b15018a0e8ac1a280a2a0915008a0f0ae0e1406150d0a8285008561c140c15020a820500057e1fe40fe503f286f902f9407cb0ef206f28179433c813cb807907b941dca06e41ae582b900b9439ca0ce404e5e08e400e50fb283d901d961b640b6501b287590359702b204b2805943cc81ccb03320d328299404c838cbe0c6404650432801907e941f4b03d20dd282e9407483b4b836901694334a09a401a587a903a940d4a1aa40aa5e02a41ca5065281290229600a41f25079281c906c9705920192874941a480a4b04920092878941c480c4bf868902894044a1c240c250212c1048004a1fc507e203e2e1bc40bc501e287710371605c419c504e2807107b1783b101b14358a0ac402c5873103314098a08c400c5c3e881e8a07450da205a2c06883a8a0d4502a204a2f8051079141c8a06441a450522c0488388a0c4502220422e00441f8507c281e106e160b8403850ec2836101617866102614030a1e840e8581a106a14150a02841c85c1908090a088500420f82c1e080e0a1b0505820182fc3a081a0a050504820082878160e0406050d028281008170e020602810141008000b0ffc07fc81fe437f017f3c07f03bf20df902fc0cfcc13f003f21ef9077c037ce1af80af9017c873e033e604f808f9007c87de03de7c0ef036f20b7901bc0ebcc1af00af2097900bc0f3ce0e7806790d3c829e009e61c780c79023c821e001e787ee03ee40f721bb80bb980ee076e41b7205b819b9c137003721eb9075c035cc3570157202b90e5c065cff812e022e401721f380f39039cc3670167203390e9c069ce05380939009c878e038e606381a39051c808e070e7830e010e4107200381fd983f601f6437b20bd803d9c3bb01bb205d90cec04ecc03b03db20ed9036c0d6cf82b600b6439b20cd804d9046cc01b03eb20f5903ac0dace0b5803590eac835601566095801590f2c83960196786960296404b21c580c5981160216400b21f980f99c0f3037320b9901cc0eccc1b300b32199904cc00ccfc3d301d3206990d4c054c80a661c980c99024c8226002670f8c078c81c6436301633018c0e8c834640a301233c02303c320e19030c0d0cc143004321c19060c020ce081800190ff483fa01fa61be80be901f4877a037a7c0bd033d209e900f40f7483ba606e81ae9057480ba073a706740274823a401d03ed307b403b486da416d006d3c3ad01ad2056904b400b4c3cd01cd206690d340534e02681c690634811a021a600681fa907d481ea06ea7f05d401d4876a41b500b5219a9826a006a43d520ea806a9c3550155202a90e540654c0950115200a90f940794f03940d9482ca406503a5306940294824a402503c53838a018a434520a280229870a030a4085208280029f0fe407e481f243790179203c98772037240b9219c809c9c03903d920ec903640d64c159005921cc906640264f0464006487d241e900e930da405a480d243a901a9381520252402921e480e49819206924149202481c49f831201124109200481f8907c4c0f1037120b8901c40ec4e0d8805890cc48262006261e880e89034486a202a2780a207224191204880889802207c241e1207081b09c161006121d0906840284c121002121e0907040304f86820282404121c080c090204c101000121ff107f803f8e1bf00bf101f8877c037c605f019f104f8807c07bc783bc01bc435e20af002f1873c033c409e208f000f1c3ee01ee207710db805b8c06e03ae20d7102b804b8ff00b80f38839c40ce034e20a71809c071c418e204700871c00e03f620fb103d80dd8c176007621db106d802d8f0cd804d8806c43d601d6303580d5882ac405603963832c012c4116200b01f3183cc01cc436620b300331f0e980698814c4126002621e31838c018c434620a300231c38601862043104180018c3fa01fa207d10de805e8f01e80ee8837440ba033a304e800e887b441da00da386b402b4405a21cd00cd181340234401a21f500f51f81d406d4416a203501d5106a8c0aa012a201510f280728e06501a5105288094071460c5004510428801407e4783e401e4437220b9003918764036440b2219900991c03203d220e9103480d48c152005221c9106480248f8224002443e220f1007110d88c162006221d1106880288e091001110f088384018461a100a11010887040304781040204400221fe00fe181f806f8417c203e01de1c1bc00bc219e104f000f0c3dc01dc206e10d700570fe02e01ce1067081380238401c30fb007b081d8436c016c380d8075841ac2056009618058079841cc206601a61e0a6002610e30831801186086000610fd083e801e870dd005d080e843b401b4302d00cd08268403403d43e0ea006a10d5082a800a843943065002508228401403e4383c801c8436420b2003218748034840a4209200121e1e200e21031086880288602201c21061081080208700100fe083f040f80378305e001e0877041b800b83f0ce004e0807043d801d8206c186b002b0405821cc00cc1c0980118200c10fa007a0c0e8036820b4101a00ea0f06a002a08250402803c8307200320869041480048387100310408820840004187e003e040f021b800b81f01c00ec0836040b00330304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1665060a829b43f160c5306858232c74812ec9986482a4c110608230b658272c3f2609530bc985fcc49931f151a58879942d0130c98f9682c8c73621e4306a18298c3b9617cb0fc98594c2be6084b1aa4c7c544a93166505364e52610021667067385b9c40a20dbb05968d024749309cd0b784a9261002172304d082a842cce0ce70b738579c3c821e2b0b9582aac12561f2b0b55836ec15f60aeb0f03879ec165a172d0b788dc04179a360898c4cac446e01218984688cc227d130d290594826643c5d2689858e8787410052a89845685ef410060d1d060c4b2263e5a179306a987e4c16a608b3052585ea45e1309c905364dc261b76270984958ec263c5633089584c84c43c5533098f208200246130b7d0af64f42616461f8b04258314c2ca6162b0be58a4c414c53e09865487e725c132d0104254d826488208029304cd0242de209cd0596836ec7813092b0ef58322268131723047587bac125616ab06dd8341c165a172d0f6687d8c57e30a4d0bb34cfc616460d430fce85ae414fa16c505318a7c611060dc298f8c2c8c190609c9050e831a42d7a0bc505318790c1b8522f18f968354c67620b5306a18924271e30ae505364a3c61646085305298314c2ca6162b0be58298c108a337186498790c2c253d718f96822a4195229c092b8c7e4c2f2539718459832cc3f260c5304d985ecc5d8136718b40899c619621ec91fd88348416c21fa91638c59c468e332d10459491c6115a1ffd040182df451412071852687d8a7f631ec90f32834843f523bb1971887d0257630c530fa94cec62f2624311b584f6c6115a2c91191885f924b630cc90f344e6c6716234b11b58886c62d023eb18f32834843e2936b1859185e4c14a61f930b2985b2c2f9627309658c324c14c534b18b10892c63eca17149c58c2c8c2be617f30fc98254c3b9609cb1398c298c76630c930fe14acc63e56167a9998c7ff410063d318fde85ef46a631f631298c25f42bd939319cd087dca526308450b094c4c614fa0a6c9098c24ac1b753e3186348b8c648a21f529b18c2cb44c63205106dd4e8c6149a2f809518c7d842ce1323184ae87ff244630c931c884f0c62d5216b89618c5f143f85343197508b54248631f93054985b2c3f8530318b658208a40631f5b04dd836ec672216a493e8c5b2c13961f9304a985e4c2fe621d096e8c22cc3d661f9305a985e4c3fe621d1972885a027da30d0d05fb4bb461a1a0b0d04ef49b463f26178a9d68c594c55a30c330b384cb463f261fd29168c7acc16a61ff29668c2f3c195e0905052c833242f0a0b290bd4822cc19661f930629831cc2f660a991b20857a25aa308ad0b918200c3ffa0d7d0bbe8e28242a315e91f28cd14419652e518b1083394162926518bc98294c3f2616530b6585f2c5e412c518fc985b2a68a30c530bd94914618a60cb29c28c828410063aa10ffe4814612561e2b0f204be462d2a17d49bc8c22b42e4608031ac887ff2672317230f4a82cb47a220d2c9ac8c2f8c3ec60d8504be85ef42bd921918b91822241a2616a505f187d8a75231723041285d143ec61fbd0ff14b246115a0a5d0bf24924614960a6c9c48c57cc3fe61f9305a985e4c3d6616810b108ec462e5208689588c79ec3c8216ab05554f4462fc637c09688c5aac3dd616f09288c80841001391185498298a522308ad0ffe87f542ffa161d1b08c2974147926118b5283224150a2f809908c314c185522118f968214c3ca60d5306298254c16a60a8b04458292c196a0a6d04a1825d277c308910f184af86144209510b1848f863e5a2861058a82884124216810bc98294c1aa61f930b2982d4c2d9617cb05258ca8265c30a63053685f2c2ca6084a9a70c7cb43b9617cb0fc98594c2c96084b053687af4143927618f9585cac3c812b6186a285a9266c316bd0f7148d863e5a0a8b15308314c15ba1f5d0fc5829b262c31fff1b3085d6411b21e4e9b30c7ffc3dce1f590bd34a98619160a8b0fc98314c2d960bcb17908e18615261fc29430c7cb4164615f30bf987e4c12a6178b0ee58272c5e4208a311504f6862f86095304e54d68618a61eca92d0c320c14d939a18fc9822ca534309550f0a8582c18a61df29750c22b417ba083d0af64ea86115a29210b914ca865e4222a1854987f0c104609431250c7c0c14d938a18fb18a286177a15ec9850c2c4c2d4920a19610822b27e4308a906e04bc863e5a0b2311908298c140616030be148c86192616430fe14b4863eba3521856e829b24a4309e3058e821f2524326210af68797412fa1e2304f187d8a4c4308ad0b9182c74177a1e230f0987d8a584317dd0aee857b24843324105d94e0862e3a091d04014c0862de220218f2082bac3e56172a9be0c7c342e9927c1863d859ec12561f2b06dd8bd041a592dc18b1085a026b8317fd0ffe8587410f929c18b408c70614da21c186a982d4c14952ec184b4833a26d830859064c49b06155216809d60c22b42e46173d0f9e85ff279830cb10fff8787c2cfe16709c60c2934770128c18b2685cb26183092b047548306100217210f204bd062e460aeb0f038d20276831e4d0fb14ad062e5a08030ffe8f5063bc60d130fb14d5062be61df30fc98314c1216160b0b6a821546c830c7d19c0499062e2616a49d20c79f43ba92a418b6482ba264831f9306394890619621e770afb859c268831f930af9491063bc61f629c20c354c2d01284185758781c770120418b4082d4c1aa52f818b91823ac140e3b818b788ae06179a1f6299c0c2af42ff9238186588225c2cae16709ac0c32c414ce1f670b384a6062cca176510c0c32c43e5a2a810b3887efc12fe0a6c9540c7cb4103e0d1f05364f2061a1a2c818b6682cb269031f630f2685bc271030cb10afc82fbc2ce12081865885bbc187e16709b80c22b43fba1ddd0af64ac06146a0d149980c5a042ce20a531680c594c18653501865885fbc177e16709480c5c8c3ffe2201047f833fc2dfe1fef0bdf85a4c13261f629100c5c8c3ffe1e9306c982e4c2ffe091f0f3f827fc3ec5) (ReplayFast.packedGroup 6 0x2b350612827e43c820801046082f042f8217b906088310c1ac20ce119d882f3c2d020a5906648f4d2566b16a505c2888d44a693d3586348799415223bb0929ac34e4426a1f44949ac200411421e40909ac20043fca0c0d1a6c858fc11fa1fd50fe087e82446b0b23040982d14195e0c590594821a411660ab30fc98594c3fa61dcb05798d40414c61689054982c143f8935d58bf8830424bab16811ceacd40453ab0c5118eac5a242c6121d5840087c843c812ed584e8893526dab1e2b0b9582aac12561f2b0b558201c3c0e1e7b1c28493567f2a0809102a88d5261ab0ad305058238412a92f55845687ff42ffa1f130b0e87d0c2bd923558b91820843d4209a110608313c13be1e2b0b95824ac3e561fab04f58206c11361f5b0bbd85c6c3c0e37650b528e0543ec6094d065f4815647b20afa9fcac8f643f5609eb040d8226c3eb6177b057d82c1c19620b230b91820843d4209a110608313c13be172b055587cac2d56171b0f03879ec5bca37650b528e054170a1f6304718d064179e0905052c8332418d208b3055985acc3f26165304a987f4c3ee6178b0ee582bcc1396350105318324c3f8a1609110ac7cb43c8616b906e1832a44b413815845685c8c3d2a1663058982d143ffa17fd06b4858741252087d0670820625bcb0b230b9187814130a16850fb182f3c10260a590664831a411660cb30fc98314c3b9609d30bd982dcc14c6088304de87f642bd209410b484dd9619620b230f1285cc413ba36a506048358419c20bcf04828296419920c690459832cc72e21f930629824642f0a0b290fe987dcc3b9617b316688d4042bd21e0904de85ae43c860a6293d2c7cb42be61df30bf987fcc3f260c5304a982d4c2f161dcb0f258272c3d6631f105364da963fe20c109352cea142e453aa598a28eb147a4a086f0b37826bc3d4209a11060878ac2e56092b0f95836ec15d61e07059685cb4448a1e711fec4f4962e4608f919ec82cb41b1a2125170288512424b172317e28cf64190a0b2d0b968793441821e2b0b95824ac3e561f5b057d8781c2d4a3ac10b8987d8a5f8b33d9059685cb441822bc58b91878ac2e56092b0f9587d6c15f60aeb0f038eb042de20bcd044487d8c2fc616a49d62c20042e460911068882c442ee21f71046b82c5c11f208b106b582dac2ed6092b059587cac140e085b0bdd82cb42e5a2eb912a2c5c8c2fc615e3051c4c5163db2364490a2c5c8c100a0c050b524d9162e460ac31a22826343cae2e789122c5c8c718236789622c29345701344590c28c614608a1ea10b474c1164f0a33d90b96859343d42178e93c2c5c8c67b20b2d0b9687a84134220c11b3c8593c2e560a4d11824c6163d42161690c2c26a46f722d051c4282684172d3a8586b585dac12561f2b050385eec3df62b4105964e2162e463d0519ec82cb42e5a2a490eef8c5e4149a20c10b9588c163e5628409e82ca92415dd2d058b9187f946c0a080506028325c6bb216a51702c8f643eb536058b918e5e46ff233d9059685cb4149a20c10f1585cac12561f2b057d82bac3c0e3ac11dc04dfe6100208ad0b91824442e2208d71bbc8293479f2092b050387d8c3d9a0b2d05dd87eec16560cab04ed832ec17f609fb147c4f3e6115a1edb045d82bec3bf628f9907c8ece418e920f9845687a5470420d649bbcc22b43d2a172d05dd82cac13b60cbb043a87ed44af3089d06b24e5e610ae317894bcc8ce4164531799f3c8cf6416593e799b3c8b9e667b2172c9b3cc5c8c3d2a08210b90883043c56172b049587cac13760aeb0ba685bc42fc61f0904448e1626f73097106b88cf64165a172d0f2685c8c41821e2b0b95824ac3e560afb0f038eb045d731ecd0fb14dae62e46172d06dd82eec3f76092b0595832ac18f60a070bd5857ac2e0e09fb0fb185d9c1b222b3906044ece64d120842959cc7a54683216e0919cc22cc2d661f9304a98772c1396293985318c4e619260822909cc200415421e40971cc5c8c3c56172b0555824ac3e5616ab06dd82bec3cf60b2d0b968dc045e820d130ffe4ff663d9a2f4097ecccd8414d937d98468879024fb31e430b5e8298a57b31f0d0f5f4cf661b7623d984958f7663c5620c096ecc59343d7d35d98fff820843e620b310b9889364123e0cff0f73883043c56172b049587cac1b760aeb124c4d366146a2ec8926cc22b42e461e9515248f96412060b030f368798c2dfe15e71060878ac12561edb045d826ec1b760d650b96831d42e993e599c2c85c842cce0ce70b738982254b30b2d06dd824ac11d61deb064485bc248b330c106dd4e166729220c10f15834ac2e560aab049582cac3e5616ab05d587eac1036089b04dd836ec15f60b0705f585a6c15d6171b0f03879ec75823c99062785a3c49313c999c4c831bc135e24999d2482cb2713317230f4a889a43efe0aff06138255c17ee17ef0ff78217c177e09df0b788277414120c11064487b845c321f8d1e0c4b8662e461e950608835843dc20b6917f48f0666832082d0fb14d066115a1fbd0ff185ff410061e1d1ff4c21742bd92fe98f96822b4164617230fff87a54169a08e30ef185ff410060c7d042e857b43bda2a8906b4823f42c7e0a35173487e4c2c6608b3050582d2c2d960dbd04aa879947ae208690fd487714178a0cc50f628b5a43c860d4319704b5a61b861dd90aec877c41972350104798314c10652e698f9685e2c1a960a6d06a185d947c1122698b9182cb42e5a1f8d13d485d743ffa080306898778c3ec609dd057749ea67b5233a9050f8e922675329a90b3b8e9227b5317230fb785bc4179a20710f4f4a6a62e463a490b0285c7c15de3c810f77828d47a512aa9845687ff410060b7d055e857b4551208cf1454c241414b20cc90634822cc19661f930629826cc2f66232984b482ba27a5308ad0f4a830447d120d610f708aa242bda09290b4e83064157a2c290434831643c5e0b7d05cc4b0a63e5a08b3065987e4c18a6178b0b05829b42cca09549be4c2964199209bd063487b8c64220cb29ee4c7cb43ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa630f218324c108a16130fa68322417d638638595834ac4181306386a1829b240c71ec90f3287d025f4717230b5287a1446453ba38fb185cac3e561e0691d1c5d9419520d150fd48299411920a9c94d1c2af451520bcf0bde87ef445461e7b0b5582aac418228229151c22b42bda0b7d13914d28e4ae216809251c5e2c14961f9305a9857cc1aa62b010fb285a024e4717230606822dc7a462323912187d8a7a4708ad05a2883041a56172b059587cac2d360887057585bc42f320b5d1511c20b43e2532238459832cc3f260c530bc58772c3c963cc29411c3034116d30238b91833ac3dd60b2b0b5585a6c1a0e0b9919e1c2d143ec523c38416832227b8723fd045b87e244c860d350f9a858fc69b209de9f61cad842de12ec385498220c104526c3840d8226c3c320d1d049448b0e3e560cda9e61c7cb4115a0b230b9182af42f7a1fbd0af687d8c2d3a081305368298c139216650541828727a871f2d0bc98354c3f260b530af98292c42871f150b8a859946c87176505364990e48861ef1176a8c90e520222438f038f10e3e56172b10604d10e2c1a0cbe9221c7a544a0620c104d0878ac2e560aab04ef824ac3e5616ab05d587eac11360d5b057d85c6c3c0e1e7b14808da0c7d071ee106084ba0e3cca1f149b41c3044650608031541c2fa44e053283845685c8c10ba16fd0af68347469b2163f0bbe823f43ec60d690f42830624e0708ad0b918de4410062a890fde8d4c25a070d070b5587baa4a071e951060826843c560d2b0b9582aac13be092b059587cac2d560d7b057d878ec18761e070f3d85a5452021ffd10508a44469b2163e93fec26f4148a0a6295fec3164762133fd85218298a47fb1f2d04e88ea74577a0d05064887a243c6215d30ee982f4c3f260c5304a985e4c2f161f5305b985acc2fe627bd05e7899f478fa397d0b40823046f7a2c6d053685a74615a0caf047e8e9742c7e2ff504ef4e5f63e5a1ec9140e82d843fb20a6d0ff687d024cfb0c35069a87cd42c7e24c904ef4f1f63e5a287d1e1e85a04503a0a6c943ec7cb4118237bd1d5e8daf414d937bd9588820024f7b0a590664831a2577b08010f968c234745a201d05e78cb7467ba20bd04608daf414da2b111d5e4daf6139208a90fd44eaf6100208ad0b4e857b42f7a2051040082bec2ffa290113b08781a417b1f2d04568f0f414da169d140e85a0414a6165306198d404141216f1047582bac3dd6092b0f9585aac15f6167b0683857b4520217bd0bfe4f0f613920c6905e287b14190608230b6587b2c3f260c530bc982dcc2d020a910fec4cf7610021f2d19ae8b37414da09c9063483164195e08fd0b1f8a4d413be1e41051a823044b1932dd86588212c69da2bec966ec32c43e5a172b055587cac2d560aeb0f3d85bc458da0a0905368b8242ce1335d8b4e8c2b4503a0caf047e858fc5f3a08c11f2e8f1b413bd3e5d9d2e8b9763cf616ab05558a4d274bb08010456857b46e0217bd0f20878ac2e56092b0f9582bec3c0e290104014be76575a168104ef8294c2ca60c331a80828242de208eb057587bac12561f2b0b5582bec2cf60d071b808a5b2753b1f2d0456879c43de20b89184682f3c19c23a2d12168bf3462da09df1b808dbb457da201d1636829b42d3a15ed0bde8a0742d021793052987e4c2ca615d30b65830cc6a0216890f18890741126381d0fd482e743f85241d97ba8200a703b1dd904114a0763d920ca90fd448076116616b31eda87e4c12a60a91147a4afb62f16084b052587e4c2ca60b530ae9830cc1aa635010b4085a2415221e309b76c32c43e5a0c011eda8b1b451da0a6d04258d3b65a9a16530b448ab4251db08ad0b4e82aa4615a15ed0fd4832bc2f7a08c918fa8226c1936092b05958281c2df6296d948089bd262db3fad06008f6d458da3a8d043483164195e08fd0b1f8f1b6146a2dcc9636c22b43bda09c90af6831a416fa0c5906574feb6115a3e2d15d6857b43bda3f2c95d6ccab43f2617930fe985a046a020a91197a85a24146a1e310b1f82f4c11fa0953065785acc615932ad8459857cc615a0caf047e858fc146a17650b8a4c2b618b21f2904344fcb63e5a258d0536828d42f160a4b0b1f87e4c16a608fd04598354c195e1681062c87b2418d13e2d8b4e835f44b1a0a350b1f4e8b6186a0d350f9a858fc13be2dcd197a8ef32485b302d14808df34140d302d97e68e7347d9a1ffc97e6c31ec6f9b092b0fd583042779b258d0b4085d942f2634410b8a4b736696215f31d8685fca739b370104ef89b342ffa3ecd8afd85aac18d60c109366c7cb4115a0abd0b0e857b42d3a0a5d1026830047b6a2e4d0ee282f145a9a0a6d0641827242cca0823050e87b2c18a61e4a96a6c5e2c10961f930b298574c1866163106288d4025c9b1f2d1bfa821a4139216c1053685e2c10961f930b298574c186616310b448d402409b258d051a8ee342c7d378d8f648272453813b8d8f4a830443f56092b0fed858ec2d2a1fd492c6c7cb465ea16810bc98354c3f260b530af98292c6a913a8d8f9682aa42e520a6d065785e2c11fa1f930b1f857cc5fe9308d852c8332443ea0c69045985acc761b1f9304a987f4c17a639d49e86c200419c22c0d05e782af443ea08030460879043c560aab049585aac3d561e7b1b8087e82781b09051ffa4b0361ac20ce105e78241414b20cc910a8831a27feb0cc90af44bfd6146a34b09bfac31a43e5a08b3065987e4c18a6178b0f25829b419061665050e4a7d611821e4098fac5a143c3121f5852c8332464e92ef58510824842d0126f58b91891c43efa1f62997ac2a443cca1f150af985fcc3f260953147ac7f4c17a635011fbac5a243c612f758f4a82bec3df609fb0afd824ac3e560cab0b55878ac13360c5b05ad87f6c2c7609ab04ad82b6c18d60ad90b4a89ed264eb0c69045985acc3f2609530bc987f4c17a616811a8082a442d1237b58528830c24f6b082110ea8313c526a21b504ef4f6d6116616b30fc98254c2f261fd305e989752436b080105618d754181a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22cb0fb28bd2c779639cb182d4d0ee145215ec921dc354c67620b5304a18924240770cb10590859e47a86209b0af9877cc2fe61ff30fc98314c12a60b530fe985ccc2c160bd30f5988b6c2ce136db866d85eec2d4a17e304964cb6e10f2320a916dc7a242c621e310448832442be209f10b4085b0446b53f5b8f968aff4615a0c5912cd85a0256b717bb05964cd6e12a2168091adc7cb410d21fa9052c830a42cca17ed04aa4c56e3b8a1e3090adc7d943daa2e5b85608330410d23a5b8ee2858c254b73c5b1a4d8be6c51353c5b8af985fcc3f2609530bc58a16e1396305b91a5887cc59953f9b8b408be6e2f260d530fc982d4c2d960a4b164d48e6e69623eb119b58ca6c2d01259b86348572414d9299b8af985fcc3f260953174dc7f4c17a62e0a934dc296418513a9b9905859c2553708850b524ca6e2f261f930b658b26e43e63f1a9a4dc799412421f149c4dc220c1051289b977a892c42d01209b9a588bd2a7e370b2305298d32c6761271b9ea187c543cca3b6a998dc7fcc71220b53069087acc10d1251b86dc8984415b1291b8f9682c8c3ffe381b0af9877cc2fe61f9306298254c3b96174b04e58298c6bd60dbc9c0dc806c3eca0a210b8a4806e3e5a0b231ce58bd2c14a63d430b29824842f963eeb05318d7ae17da313892f5c57cc3f26178b0ee58cff414d93eeb8f9682c8c2d023bcb10658294c14da165305218e32a59d70cc31d654d3ae141a17669275c22b42e461e130f2e82bf241d72051057d4fdae18020ac917a588b4418d13b6b9c488d2c42d01336b8bc58292c3f260b530af98354c2d0234b10fb28b6ac2fad3e6b8b52834b440d60b2c9335c5a0c10453a6b9de5829b254d70a9318184c9ae2f7e08b513d54f1ae2e461e9505f1821f248d729a104aa87d9469460a0a9035c5f8c6f553fab977a892c45e9537ab850685d324f571fff0f3f8b0ac17260c7b10988baaa5b572ef50b8a4d6ae12160d8b06a5877543f3a094306664faae3e0608229755c5c8c131a0d8d06964eaae3ffe08b50b9a82f7a45570bb30b65857a42b8a1fc29255c32c416460a8d0f468315c2e6e165505058c4ac2c153b2b865882c8c3bf21ff90b8b87d3c186e09e905d985ecc62571f93062985e4c3be62f4a9b15c2c242ce1262b850585a2c54570c4d04aa4c8ae3ffe08ff1750833fa58571fff053f8ba843cfd382b84e682cb250571fff050687afa40570b2b05f5832225f9717830ff14df2e10460a931ae54ef2e2f160a4b0fc982d4c2be60d5317a54d72e164634e1149c4e72e2d9609cb0fc98254c2f2617f317a54db2e165616069365c7cac3d753acb8efa82fd4141a0ab49165c9d2c46962ccb8f218e2c269971e430b298e32e2f960a629465c7d8c3d9a1f129065ccec471622f4b8b408bbd45d05274b8b8a878545dea1665117848d2e5fe60b229ea5c33842c312d4b9750879ec2d560aab10ea4a52e164615d30be987e4c16a6178b0ee58572c7be52a4b84a982f4a6497320b1a804892e115a1e9518c54b12e1646178b042587e4c2ca60b3305d9830cc1b6617cb04148d40414c61f6104de8cc2a7b1708850b5287d6c4b17092b0f158875253171dc50af44c62e3c560aab049585aac2ef60afb0f3d821f42bda097d05fe4f22e2f16084b052587e4c2ca60b5305d9857cc1b660d53048a87d942d0217611985c57a413d2085904b44b42e14b216c906344942e2f16240b0fc98574a62170c6f063c8ffca7c170d2116e04b82e19620b2119058e82e2ce22a0b85288c75264171e890b18878c43ca208910b404902e65ba1e890648878c260170cb505ba4802e3cd21f189ff9cf70c18dd2ff38af985fcc3f2609530bc58772c13963df390f98298a5be723fd06374d7ce14b20c69043485b2415923d7090f9c7cb415261fc304118350c49413af3845687a543fb6163b063d85a5417aa24f38ef2857b271e708e10f2a4a3ce2bc20b511899483ce3efa177d0657858fc4ee70c59059485e1410d208b30fc987f4c13660c731a80879a417c2171890b9cf50c2d013e738f9582baa5ce7227304fc4d9ce2e4617450b8985bc448b20b2c9139c23e46bb13c73851a87b9258e71f2d17d9832a47ae20a6d1031881ce2f161f930ba94bece3e5a0b231fd885a042f260a5306a987e4c2ca60b53045985b2c2f960a4b04348298c14da0bc504418350c1b852ab3862c82ca410d23fb11a51822ca696727331060878ac2e56092b0f958226c15f6171b16e949cce115a20c10f15824ac4d852333847587c1c544616f09a99c7cb47b92363312518bc2262671793046985a043eca3f209b19c7cb416463dc91251829b46fa61f9304598c3543f5216bd04548298c2d0217cb17e9c594c14a537d38fff85e4c12161f4b0b40879f43eca1dd496e9cc34c2c3135d39c298f94c19c216851fa9822b4181a08b710498c7d42c3220c10f1585cac56a6092b0f958347415f6171b1869c2ff43efa0d689fa9c5ef4181a08b710498830456a71e2b0b95824ac3e56081b0fad85c6c125216a5040c82d141ad13e5394118b94e41820d2b0b9582cac3e560beb057585bc42e8a34538fa888f0a48a7091914d14e14e2e460c0d045b832fc7d263dd904958206c12523b130fde88c8a472717230f1585cac12561f2b04f58781c1812094d0fb14fa4e115a17230b36877b42f7a3f13067085a141b223dd90495827ac181220c104a68ee8a412723d9044d4fc4e115a2a13068e88f647627089b0fad82bec6a26082517d14b44e5a220d069a89c5a943c320c191060820442e5617fd0f9587a642e360d689d09c94442de12a139eec824ac3eb6097b057d82ff410060c7d061a834d42c7e32e3057e8e18c19f527e38f958781c3ec52be3862c82ca410d123e38f968241414b20cc913de8a2a472e21eb30bb087e5416a624a30ff9829b42eca2b009971cb38c11661f9317344b38e71c616f11e2182baa71c71f2d059185c8c1a8a1f5117d1878946bb209fd173487e4c2be622430fb18238c1b0623a3053687e2c10960c530b29858ac2f96) (ReplayFast.packedGroup 6 0x3a7b044882a443dca2b4f06ce8e182699f358f0b388e33e3d123be09467c3434754930cf851f87bbc2de13f4f9d608bd3e115a1e951ae049d3e6e1e35f29da7c813c3fad2b4f86588e63c46f63b8f0b3885a242c620c510b40879942ec20ac90634822cc196629790fc98314c1016160b0f4582b2c152a0c4d0b4187af43ca9204f920387b3a7f1f17fd042e8200a6f1f0c3317e98ee3e3fa60c330fc98594c1166084b1fad4d63e2d1216510b184e63e2ba60bd30fc98254c2f26178b0b598fd6a4d1f0bbd149d8200a551f1e950fd585dec15f60c110bfe8338410f9388f91db8983a511f08ad0b9187a544a413f0f9b878af8a5e1f2bf704004dc3e164608b30b5987e4c12a6178b0ee58272c43e6250f85318790c7661290f8fff8a40417261e070f738f10c2d6d260f91fb8efdc1a8a088916078bfdc41812c0f840082d9c10ce0a351e3b85e9c19421e4117fbc34343c56213105964efde139a33f695fbc32843c8133f7931d880c247ef1fff055b85adc134e0d37051a85c8c139a2af706a285d14106e3c77163385f5a55ef0b2304e68e3dc12561e2b10ea8a1dc2fad38f78b9187a54777530f78fdc82c943e4a0c250f12881dc146a3d77055b8d5dc134d3d77847c82be46bb135778fff8c5dc2d6e1ea111394c5de44ee3677047c87cc44f0936778beb87c8443aa1e2b04958c75a44ef09a9123b4f1de18b20b29198d89c6a48ef0b2311398a1de4736253b1864481de3ffe0d3705b3834fc3d4208f9059887cc47cb123b78fff82744648e3f9719cb87ee4164a0c251dab824fc16ce0d3f04e68aada756f0c530ee94aade1002354714eb823043e4217c105e087f04568e0b8f0644824ac17d617eb0ff587eac15f60b2b0f95832ac18220d9b059d829ec2c0e165b0f5d87fec3d360d61121b8acec165e1799137a82df43efa0a231675490de19620d7905d782b642f720c4319d885a04152220630ba987d4c3f260c530fe98774c2ce21e890f184a75e652e31d7840087a543d560bab0fd58226c1ab60afb060887b843c821fa10b9582aac14d21f790f9585aac3ffa08030f03879ec55053b578fff877347aae266704ff4f55e4aae32571aa34d55e12561eaa92abc20043d2a0bc10fe08322417d61feb0595832ac1076093b17c84c95e10021e950f20834ac2e560b2b0f9582fac3c760c3b17634fe5e3ffe290105c9827fc1a7e1dcd1a934ce5e504e09cd18cb8c58411b209590b3c8ecec10cd31979a738999c6d2d3e97854a879525d2f243b0f964da5e4c2e0b6704bc88a5c652f092b15a348a5e100217230f4a87aac17561fab0fad836ec15f60c110b52834b43dc21fe90bf1877a42ffa080316a582e3c56761fa1059785f043efa0999170bc7d8c6d96169a930bc879c682e17a70b3c88eec12561eab04304d05e6a8e201706968a05e1b76092b1ad34805e3d2a29c70b9187a5417561fab0fad82bec182216a50f7087fa42fc635270bfe85df43ec521e795bd82cb44dce0d2c9b73c79ec5aa126e78b9187a546b4e092b0fad826ec40d616a49a73c35142e8a26671b3382d9c10ce08791d9d85e9c56f60d2d1ad3824ac3d560afb040085c8c6a4e0ba10fb187f043bc627a717508200a6ccf09791d334999e734e093e9d33c5c8c754e0b2f1d9d82e3c58cf21d516a5878ac2e56092b0f95836ec15f61e071b04834b24f4f1e95053d859ec16561f2b0f1d830ec5f2135a7840087a54794d39a7845685c8c3e7a08bd1d60820d415f6092b0b1d4ea9e10021e951253824ac794f1e2b0fed858ec544d24a78b9187a5417561fab04dd836ec15f60c11069687b846a4e1f6305268f09c7676172e9a93c20043d2a16070f038241c16561f2b0655878ec2e560a3b1513c79042d2a1fc10bea4f09e3d2a174d0fde8200c5a96178e9413c22b43ffe1e9504ff87b9c1a7e1dcd04bc88b1c6b8e0d450ba28931c2d5d35c78f4a8d51c6d8e29c78495877ac3fb6163b1763cbcec191136c78fd5836ec18220d2d05068851a458f1fff18b0879644e7534c78bc5829b2498f3b3b0f27887541a56172b059587cac3c760cfb061d8a2ea568f08010f15877ac3c820bc106444d51e10020b2d152c836ec1782205090a3c7a5417561f5b04dd87b842d4a1e850ba64c91e19620a351ea18feac2be617f30fc98254c3fa60bd317fd4fe1e3c56092b057d8eb046da93b8785918c61c52360a9305718208a5b0f09cb1ce58254c180217f3144d4c61e3e5a0b230f5e826f4703625eb1c584ea1e43220b2d06968778c6f553c878fff8e21c3dce1e3505b34e21e3ffe08b5049a834fa410f1fff0bd3822d43c9d37078fff859fc116a1f669583c7ffc16423d43104d857cc2fe61ff30fc98254c16a616d3048585e2c3e960bd30f598fd6c42b617e10f6a857542eca1e7c9203c28d454b538078fc987c0c54d530079f1d82c8a400f0a0d0bc74ffee141a0b3697fdccb6c2ce137fb851a880ea4ff71e9515fd4efee58a21fd295fdc7f6c2c76169514dd4f7ee2fa6294b05a98324c3c8615cb0fe14c7ee3d2a0dbb0bdd87eec12561f2b065587f6c2c760b7b04fd85a54522134fb8599822cc18521fa8947dc7ffc3dce17a715bd8bdee69d60b2c9bbdcb1443f85277b8fa08aec43ba52b7b86dd8c1ec3f75237b8f9685e4c1aa61f9305a9822cc149630ad10bdcb42c14d93e7b8f9685e4c2f1638f10b404e9ee7c1616810f3282c5244f716951e3dc5f5417ca1e409a3dc22b43ffa17fd0b0e8f1aa60f7092b0655831ec140e09fb1a1849eee56621e069dddc7d6c13760dbb1f3548eee3d2a1fdb0b1d85a5453762b3b04334a6ee11fa083498ddc7e4c1526088318184baee1b763aba9b5dc32ac3f763abb850682cb2557708010f4a879043c56092b05d587d6c55361ee0945dc5a54106a17d504ae833f25e7716950fba85f524e7716af1d9dc2c8456772be3199dc22cc2d663d3b8fc98254c2f262e9a929dc7c8c4695393b868685ada527708ad0f0e858743fc53e3b951d87c8c46963faa931dc7d4478113a3b9b6d85c8a5477)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb10591921843bf2081f0f58836c478be2e9f2e3082c542cca0d9505ca94a84c5021f93043485e4c3fa6178b0b4082aa443015c61ba30821a45a1668a0ba30c22cc19661f9306298f9ec2f661ebd1520521863e5a0b233480878f4155a0ca32dd09a28410d208b30fc985e4c3fa67e210b4056e86a5421f930bc987f4c2d025ea10ee982f4c2fa60c5304a982d4c2f660acb0b5985fcc2b9627bd0b8a82c54172a1ee90b418571410455ea186588a7542ce21f610b8287a243dd216310bd985b0418a60cb3043454a863da615d305d9857cc2e2a0b1505ca9d286f5821ee8aa50c32c43e5a0b230ffc82cf4d20168a1865887cb41646179d04e08f67c2d020a6d154085e4c10a60a530f1e82cf43f260c530b298574c176609f3061987b946b1e16710fb088e7a9a431f2d0591821b4140616033d109c4843f2616cb0be15c4862f2616813510822a410d17e21865887b04138208690b598254c17a629d52de05e88615920c693510cf6842d654a218f9682c8ca7821fad04368280c2c060ba30bd185b5c167e0a3524108fac47ed625710af95208619624bc10b8a857cc2fe61ff30fc98254c16a617930fe982f4c3d662f9f0b4056f062ce21e890b1852f063eca73c19ce585f0aa7831f2d35c093304e58208b3065985acc3d661f9306298254c16a6179304e985ecc17a61ff32560828d4595e1f151f588592412927ac1057487e5419d17ac184e2824142e0a4300a560c23dcb08172c18f96821a418d227bd16858792415926d40a660c32c43e5a09a506d282e9416de0d9f054f82c54146a15f30ef985fcc3f260c5304a987f4c1216160b05e994d042ce21f610f4483154e68315f10f1854d06196216890b18878241a121ed4b6a0c7cb416465841051a8d6bc66d61e3d049e834f4167a1fa306519b104138216810bc98294c3f2616530f698574c176615f30b45830cc3e2a42410fb08ae7c53014241b82087ba42e0a0c4cb620c5c542be61f930bc98242c2d020ac104ea561062dde1e3f061f8e3bae0831f2d059185e74138216811ecf85e4c14da1f930f1e834f43c7e0a0b051a85952d7030cb10f9682204190216110f0882d5c2f2e0a31051a8574c17a61f9304a985e2c2d6617f304348b42c2e2a179d05365060619621fff3480829843cc20c71064385e1c158e0b27050085ac4b2020b212a809e202c5030cb30b598314c12a609d30bd982f4c3dd209c5048290c02f10367010bc58212c3f2616530f698574c116616cb0be5821a44f7a337f0f9c98c02ce031f2d05369ac041a867d00b580c272c12a616b30654821a2c6031e91051850c063d221e30be80ccdfc3f861dcb054987e4c727d55018f5e85b245a163e510b7456406519e0986b480c7cb4713e3c5f1b3f8a6fc18021e65069085d8415920b150634822cc196616b30fc98314c12a61fd3063987bcc10161dcb051587d4c2c161e8b0f2582b2c17a609cb0fa0980047efe377f068685cdac0030cb10f9682c8c11220a911cff82a343d1a0aa30f2a87af414da168306ce85f0a73ff0cb10f9682c8c152a3d7f0b3887b942d12179d04ce836742c621e09068482424153239710ae287c1441ff161305314fdfe3e5a35bf1bbfc2a547afe3b7f8f728adfe1b3a337f8591888c43f853d7f865887cb4164608e5053687af4143a1e550af88b9fe2dc60c4c9b3fc5e2c10963d9f0fc98594c2c4208b305d98332c2d960db313de8b42c10d22bfd04e0825a4162a171506ca82e543dd215c50f82899aa6b7f1fff0afb85e7c523d29bf840082c8c3ffe383f0b2b857dc2f3e167f055187d9c187e28cf0b9b82c844a7e393f0fc985e4c2d0208c10b668d8c26e7f16cd0596836ec3f76092b0655831ec140e09fb192f494fe141a1f3e9c9fc7cb411660ccb0b6589ef45a160869053682e742d0617c2991fcba5c5e421ebd0f8287c0c15261ee29c1fc9d3c65363e0a981fc7cb4162a2dd10472885ea6fbf16f70af7822fc47bd2bdf85068267a67bf0d0d05f348f7e196229d50b3887bc43d1216310f1887b0419220b150b328eb7c4dbf0a0d042b4eb7e3d2a23b70b78823ac125609bb06dd85b34141a0d2d0ba68238c2d06297897afc2004115a1fff0b888235c15ae0857063a857b43c3a2d5092afc8edc2de1395f85d385b34165a0bbb0fdd82cac195617ab04358a97e3d2a3e82992fc82845aa1225f95b785a0278bf1f2d0af987fcc3f260b530bc985e2c3d663e0b1d574be7e10d216c10b188ee7e2d12339e95cfc7a447ee9339f8f44859c2473f17050f744f67e2f160a4b0fc982d4c11660d531f0585a0415920c68974fc7cb416421f150b8a859947cf61f930459821a42f3a09c11d354e27e6b5e0b211f0585e4c1aa61f9305a985b2c1496231f06868ffea463f351f128f857dc5935351f8bcf8b26a4a3f1fff164d8a47e2cfe1f671d5285cda7c3f172306dd82eec3f76087b049582cac195616ab04758281c3ef609fb0b6d85bc43ec63f4f06428c2826fdf172d13f7c59342de13bef8fff8f9bc71de0acf0fdb8791c179e1fa70417828bc3d9e0c49046c82e4c146a3d431657857cc2fe61f9304a987f4c17a62e0b18174e3be3ffe0a591ad7858fc16ce0d3f06248236417263c6e95b7c7cb42f260d5319d887e4c16a608b305258b42c10d2216f85ce829b27cdf3a6f052c8d6bc790e163e9d37c7ffc179e1fa7045a820ba78df0cb1059187ffc4e9e0acf0fdb8791c695d206f8504879c4711d2faf859685cb43d9a17230b2682934619e2d030fb14b6be667635f29ad7c7cb4146a3d431657857cc3fe61f9305a985e2c3d663aaf9685821a418d20a6d056489b02595f2ff510d84d2be179e1fa70417828bc3d9e0a351ea18c0bc6ff6209b16c38ee1c156216890ef985fcc3fe60c5304a982d4c2c161e8b05e987acc2c621e31062885a043cca0b4104a0831a412aa0bc506268a0be2dc608229817ca33c3fad202f945487af447c52fcf8f9685a043cca17610564831a411660cb30b5987acc3f260c5304a982d4c3de61f5304e587fcc3e82) (ReplayFast.packedGroup 6 0x9e9051a82ecc76561f93056e87d74698d6fc98f9682c8c891271c9069e82cf43f461e3f051a9a724176617b30fd9821cc3f260c5304a982d4c2f261fd30ee98262c3c1670910b405a72613d21ec50b745c72619621f2d059196a243cca70492d6482a343d1a097f29c88795415ba6470ad64c2c8cf6926749045182cfc146a70c92fa48574c3ba617d30fc98314c16a609b30bd98572c661615c526445c3262d1217c50ee2932246b425f90afa4c32c42c62262b0fc987f4cf36167498f968d484f2917b49865885e2c10961f930b2982ecc1416168b0619836cc18161671198585a24d7121f0515155e526c4921f930ae982ecc2be616cb058a87c54146a4e4904e28a62a9c9316313b708820410660a33062982d4c13e61fcb0f72879d466fd6249865885e4c3fa609b30405859c42d126b8917a5925443be60a9506298582c14a97049865887cb41b5a1f5d29c89ba243f261fd304d98202c3b9616710b4495624d7130a35054a9db843ba60c530bd98582c3d16330b0f2a9d6263e0a0c4caac4c2c8ca26239cb0ef98cdfc18a60a430bd98298c3e0a330aa0c4c2bacfd131f2b0b9588752dd131f2d0af985b2c162a0d9d11559ea26178a1fc2ad44c5a042f260a530fc98594c3da615d305d9836ccf582330aa644c7cb416460a030b0182f0a89131f2d059185c14ce1215e904f482164167a096904d9836cc3f2616530ae98294ce611670985d985ecc3f260c530bc98774ce61338cf0b4054c2619621f2d05918232481e21eb104d885c143d1246f12704834f4155a1e3f3478828d43f2617930b4087994719e5a71052a538263e5a0b230fff947c4140616030b5682ffc15fe09e7059f9a3c4172608b5051a87e4ce782179304d9831cc2eba16810f3282d043b9238cf04b78774c17a617d30fbc8314c12a60b530f1985ecc2c1617f30ae5877c414aa091505e187e3411aa0cd504df85b14178a1ee90506825a42e5a0a990bdd834a43e56091b0b34547c694a216810bc98354c3f260b530b659a3c414960add164d51bc63e5a09ad06d6832b43eba68f10fc985e4c3b9616810f328e33c17a617d304a982d4c2fe615cb15bf82c52d1e315d305998e33c3c620c910414503c695620cb105919b5c43bf21ff9040f8347c2dde0a352c2885a04168217c9154085e2c3f2615d305d99b0c2dae31f2d05919a9c41a7a1fa30651878fc146a41710fc98282c2d160c4d0b2a505c6196217930fe985a042ce21e6505a085a2414aa1e312d38ceadc2c156a71865887cb416467871054687a3412fe0c3f29c8828d415ba16553238c29b44da20a0abc38c32c43e5a0b232cd88280c2c0608a3059f828d4e7621f930bc987f4c2d0216710f3282d042d121e313b288774ae7630cb10ae985b2c178617c50f18858c41682168105298594c186679b18528859c2b3630cb10f96929442d02179305298354c3f26165305a987b4c2ba60c330525859c414da168905e490c0295631f2d04d6836b4195a5e310b77830fc98621f5d28989ecc42d021e6505a082c541b3a57310fc987f4c3b96208119bf85a242b961e3105a985f4aae6315d30b658b0c43c617b318f9682c8c2f260a5319d887e4c2ca60a4306ce87b4c2ba60b33041585f2c162a0a630f3282654f5820a931c4d87b8aa2631f2d17a585c541b3a33b0af18c32c416460a353018877e43ff21f5d2c288bd2c2d021df30bf982d0418a609530bd982f4cd863315b0f74530c6196215f30bf987e4c12a617930fe982f4c2d02167105a08fdd2c0630cb10fae96144a7222f4b0b40857cc2fe60b410fc98254c3fa60bd3222852f4616461fff06278291c1a9e16170b278793c2d1e084f104382e3c3f1e1f0f05478285c149e094f05c9828d4b0a216810bb087994b9a21f5d0bb28b61c5e96318714d0857cc3f261dcb19bf8290c14c60ce314175734619621f2d059185c8c94a2595124a882af4137a1ebd18c3829b42eba178b04258200c3f261653057d85bec2ea60c330be5824ac16561f410b388298c11d60a070b8382a44141208130fb18323c2f1e16f10f26826145f955951844889dec719d49518f969194414da0add16c38bd2c6f961df30f819d94618a6160b0f458a8aa8ca3178b1e4587e4c3e0a262aa528c32c43e5a0b410be49094614da178b042587e4c2ca615d306198e33c88a31e310b44859c2b0a31f2d06a98f50c16a61f5d056e8924280a309dd3fc8c2964a6215f91865882c8c10a608330bd98582c2d0216e90f3287fe412aa0a8d0b3854e46187e0a35125550e467f1e08acbec8c22b43d2a2f4f042e821f4100555918f26826144d1d45918b7083022f32316cd06be8ebcad32308ad0b2e835743ff951918b9182cb42e5a1ecd1da057a46115a081b0fcd820e414720c9d0f1451a4617561fab1f4156a46196278913148859c453aa225eb148c7cb43fa60c330fc98594c11660a530425821a45a167310bc48cd7cc11661f930bc98cb6ae1230cb10b3885a243c621741052a83154137a0c4cbb88c7cb42ba60bd30fc98254c2f26178b0b598eabae62326c1053654c4619621f2d251083554f42208810640858443c2217b10fd882d5c2dae0a310ae982f4c2fa61f9304a982d4c2f1616b30ae5821a45a160a6d05ce9f402f4230cb10f9695b84134a0da505d2831b416de0d9f052f85d7c3c021ead058a857cc3be60bf30bf987fcc3f260c530b298254c16a61fd304d98772c13a617b30b0582b2c15e60bd304e587acc10d20c6913de9c7843ed208e90bb4825a43caa0d193cf0859c43d127340bcf0c2c8c2d121fc506718b2c2e3c30cb13f709d2843ec23a0abf70c2c8c137a0a630b418c4e2edc30a510b1855b8619621f2d269091d842c920949053b87bdc1a020bad0634822cc196616b30f5987e4c18a6095305a987f4c3de617b305e987fccaec216711ac787b942e2a0b1506ca82e542dd157618fb085c1419d14761865887cb4164654a122b09a5842ec20ac90634832cc18a617b30b74833a43c7a1df934805158616460c630fdf9a402d2c3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16710f7887b82a10b08ad0b9187eac18d6092b0b5599c129e0b0cb10bb087d8466016705863d8281c2bf63330ad82c21646d8224210f745cc1615921761067458c162e166d050f855f4162f16084b3682c7e4c2ca615d30619933e42c6145058495878ac526959058fff858d4152a0854b882c26f43dc551058f9682c8c3ffe086d06018280c2c061e0305d185e8c3e4e0ca704eb82c3c2e3e08df05bf877fc2d5a0bff057f8279c17260c49046c822d4c7f217df2c02c7834cff168058f1585cac5c72092b0f9587d6c1b760afb0f0382cb4100621910ffe59fe6526a1e2b171c96fe6125609cd06dd82cb2e7f31e21061085a02c7f36df90f5b87a8413ba094eb6fcc274412f264f9051a9e7e4167d45f98f038db9af3f309dd04a78adec2d9a3abb04df547e619820a98b0fcdabe418661653052982774a372094f0b1887de412de1e51255c85a02d5f309dd04a787de412de62f98658933e43c62163106489e6c299f33b9f06585d3e62df23f8710ea593e613ba094f28dc901e412de1f792b149d8a43ffa0abd063e94de41802092110ea85cac15561f2b0b558781c3cf6487916a89a4e2a6f30821233c8574c3f261793048585a0443aa1e2b0b9582aac12561f2b0b55836ec3c0e1e7b16a889bd4167e1eaf259c87d943bc20b2d0fa6877528cf31631353c969e63ca21680b53cc32c414a616530619887542e560aab0f9585aac3c0e1e7b16a8921e4185e6939339c8a754546148798b918f62c3f7a0b130fb1501e695727eb93edc8bbd42f2608530fc98314c1ae616cb285c823cc178609050b6285f642ba20ab8bedcc58c4137e69b90fc9942e416d21e51349c8adec141a2c80b4dcc5e4c3fa66f390b40546e6196216890f449a2e2fd7315d30be987e4c16a617930fb98572c2d020bc30f2885b1415714ab9849082a44c9721dd30be98314c16a60b730ae585f642b8a0bc2b25cc32c43c6238cf0b449a2e62f8a16711dfd93222a1730b3306b985b2c3f927e6905e15bce6196229d50f18832442ce167398bc99cce43f2615c50b659322296730a0d04df5cce62f260a530fc98594c16660bb306d9820a466157539a34c8b26aaa7308ad0b9182c0ca6520dbeac9cdaca41aad69398f9682c8c3ffe459927ec824f41a7a1fa304318249c3dfe15ff0fbf82b9c3c7e17cf05c9822d411b20a352e1c9d16480a20a4eae1cc32c43ec217610b4085e4c10a60a530fc98314c2ca615d30685830cc2ce216890b18834243c1215d4a7ecc32c416461fff3f6c82e8c2f460bff04f382cfc185e08d9051a9a1a413ba65993bf487d842ec216810bc98294c3f2616530ae985b2c18664c890b3885f14edc17ed98fff9cd64186a0a350ee385cfc2c7e16ef061f87b3c16ce0d3f046c82e4cceb26cd93a2c9fe44cb316cd98f9685e54172a17610b4085e4c10a60a5319d887e4c18a616530af985b2c105609f30be582c54647e0d9d0f7259d6613ba469932cc9dfa41496176110205cd6619626e5904ee91a6462c265990bc58212c14967a990fc98594c16a65b990ae9830cc1aa6168105b085d8412821f4f22285b9663ffe3bcb2a2c87d1c2fde1e1f058f8299c3e9e16ef045a82e4c11b258510b4085d84e8b27f9105475d16613527a98aa2cc32c4a73209a918b09ea64b73267990af985fcc3f2609530bc987f4c17a616811c678250488a167998f9687c54a2622548adccc30fc2b9e585139ccc5d842d015399865882c8ccb323bef0b4687a3417621ea31583830facb33316125e85166619621f2d0b088784416ae16d70bcb828c4146a15d305e987e4c12a6178b0bf98850c8d332d210f965ea663e5a1fff3bf482b3c3f6e1e470ee782f3c119e082f05178785c3f9e3a6f061787d3c2f9e15cf0fd387b3c17260a352c2885a043cca50192ca89cc643ef23b4f0ba782b743eba0a910536881cc3e8173198658958a4dc321f151ce58ee1c2be61df30fc98314c3fa61f530b0587a2c2ce21f4104aa8282415221f8d04e79606418996e19865887cb42eba0add0fae8200c14da0abd0bc58212c3f2616530ba98282c18661f4104aa859c415221f8d05048273c4c5658198ba78283411c63e1f0b965406619621f2d05a098ba469360add0fae90942efd31f2d0591970a43c7a0abd04de87af4d6d21fff34f48329c13ae0b0f046f82ffc15fe09e7059f82e4c116a0a3527149a1a2d3d31fff2db491ba43e8e08970f3b85dbc2fde0c1f0f0f82c7c14ce08b53cb451ba6ced21e6531748d26c3eba68e90fb392942c5d30cb10591877cc2fe60c5304a98582c17a638cf261882a343d1a0c54b474c7ffc2eba1f5d25288209c2cae15f70bcf82efc2cfe370705c99d8a2ced31f2d0b409d9a463815b698fff94da2d6d31fff31949a5a4a6d30c35051a8771c2e7e163f0fcb824fc16ce0cf70b4f834fcf2d30b9316a59d8a2d2d360690b408354c16a60a4b2f34949a2fcd315c505ec579a63e5a566905369d9a63eba4468ab34c7ffc194e09d705878237c17fe0aff05c9909a2a4d309e72c2882d9a84d31f2d0fff911a42eba1f5d053682ffc116a7628a234da1a4b0a20c3f1f755a1a63e5a0b2305018580ce78160698f329654419621f2d05919f6a483520a8d0f46831541416160b0fc98314c2f161df3053687d7469357da98f9682c8c3ffe0a030b018329c13ae0b0f046f82ffc15fe09e739e082e4c116a4e28a0d4c7cb416465aa90fc985e2c3b960a6d053187d74148620caad54c32c43e5a0b230af98282c2d16349b048a87d74189a0a6d062a87e2c10960c530b29858ac18660c0b0be5859c4152a0a63046a87d542c8a3370a794c7ffc150e08b50b9359ca6100208ad06a482d242cd16b29840085c4410ae53298506857d2c6530cb1059187ffc3bf21ff90fa38225c3cee176f0bf78787c1a3e0a670b77822d417260a352c2885a043cca66292714c5d74ec5308032b14c962c15f566298f8a8e72c3be60c530fa985ecc15961f41067482a44178a266aae14c32c43e5a0b2329849bf243bf21ff9040f8347c2dde) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x941173f8255288eb3bef1203961d616ce206f041f9c1d6141a2faf303ac36ec3f76092b0655823ac10d677b58b7895ed619c20c10b3dac7cb42d0217930429942d43f260c530656857cc13e67db58f7282c52bb6b0a351ea1828d4413637fb0bf98a92c53a979b58f96835542d9a47550bae9075413525b153a9a859943cca50b50b40990d4a1aa49d5247285cbc57fa08b30fc985e2c14da5ed5286a82cb493aa48e50b978e63c18b2389118568ee3c196637df062982b2aa16b1f2d059185e4c14a60d5319d887e4c2ca60b530599822cc2d9617cb05259ca1414da0823319ac290c173a0a63043487ea41106269aba9ad94d4deaa5cd4b29ac32c4d7aa64352f6a943541a5a1f8d24ea82da491ca172f1cc783164d8aa7f95055e8ee3c2d023f5b0bfe933e4719e08b3063e858c42ce21f9304848782413660c732a1ac79a419316435ae8a8bdecf06b08ad0b91836ec1776092b05958346c18f60a07064d9ad542c3a17fd047e85df41ad21f630f428aa22d7ab08ad06009e754abaa0867047e85ff42c3a3af30495836ec5ef555d5a86a9275491ca172ebceac3164e3aa7f951dc752756ff2209ceb8eac3164fc423891058a50756f6aa50d50bc757b56115a172306dd82eec12560b2b0475831ec140e6b550b83858742ffa177d0fb19564481a95cd58f9685e2c3f16084b0fc98314c2ca615f30b65827cc2f9670d59dbf82c52a1ab0a0d306aca05c165940d58b78828244abd5f558ee58298adeab178b3e8287e4c3d8215f3058a51d56e6aa7b5595bd969945ef56b5584569e6442bd97355ad8a8200c3ffa6215055e831f411fa177d3cca92554d2aa092b06dd8801c16596955863d93a5292ab7f9105a783164731e5395332a9fe54d8aa3b8f267c9a6543c6166558bc587e2c14961f93062982d4c116615f304f98354c615a1ee51d3d5b156ff2a3f5b1dc785a0411660cb3267c879943f260c530f188202c2c1609411f4b5fe563e5a1793052987e4c2ca608b30b6585f2c615a0c693942829b4103a0822a9cacaff42e5208b30fc987f4c13660c73267c879a42c620cc1044c5e656fa2a09dd3b4a5a65619621f8d0af8834b42ce20dbb0504824ac4f824e9585038b542ed2b1f0f0447821643eba46990bc587e2c10960a4b3e8287e4c18a6165305a98574c17660a0b0b45829cc1b660c0b06a982a54de2a16811c6785d8494a247153ac48cc2ade2b60a50b60833048e4a08c5054c51c563cca17610f2a56c563d2a0afb0495878ac3fb6163b0b4a9b452fa2b09dd0bd357456ff221fa6b68acf1ec10014d158400832c416461e95054685a343d1a09b105d882a8c3d461f672e32835542d9a4a652d3287e3ce3ca0b693c0a9885415f6092b0f1587f6c2c76227ab10ac22b42e4608030ffe87ef42f7a177d06be990563ec627bb0af65e056bbca51e5247287cbc731e2bfd062c85ca411661f9304d9831cc3cd24be5063e87c6411320ac50660858c297cb08ad0bfe8587475e6092b175d87cfabbcb1e95057d87bec12561f2b0fed858ec135616950bea82f943f4171e5bfc88573aa3cb0b692eb2923943e5e0c592172831f4e5ca1f930b69826cc18e61fe10f3482ca4113172e58569822cc14165b64a172c22b43d2a17fd0b0e87ef475e6092b04dd836ec165a0d2d05069ed9291cb08ad0f4a823f42ffa31fb0b0e87ef4165a0d2d1d7982834125609bb3db2caa3c2e995b658f968c2b418b20a6d0634830742fda15c91c79575963e5a1fff0bc587e2c14963bcb0fc98314c16a608b30af98282c169609f306a98e9ec2d021ee5040a832b42f3a0dbd0fd4835043ca95a65ab148b52c84c94a658bae827743f1e56292132dd8a4c94a1ffcae32c30fc146a58512ad29fb642d020b690f3293e942eba09dd234c87e3c2f1676290fc982af414160854a7d2c7cb43ffe2d871fd5877cc2fe60c5304a98582c2e960bd3062a8215412820dbd0f1882fb42f8a0822aad2c7cb43eca72a516c38feac560e15f30bf987e3c3f2609532b148242c2f160bd31aa085b543daa16650660829b42c621e9d16185ca962eba09dd234c87e3c3f165629062987ff41a160c7d0b6a592962e4616cd15bd85df443aa0d2d0b958778c4fc560a58bc58212c3f2616530ae9830cc99f26f38ab92c2efc4a164698a392de61410426e452de287c8443aa76292b14878ac1a56172b055587ff412560b2b0f9585aac18fa1fab0fad826ec1b76175b05758781c3cf62d51137a9c0943efe0c2704ab82efc18de0caf234c825e415ba0c0d243c87e2c9fb27d0505e78314c18020c510b608330410b22c4b053982914153170258b9187a54bf8a1e711d435ff1612f24598afe2c5c8c2de20c110bf890a142d4a0d13069c87d12b78b0cb1050b8293c189e1f8f06238323c918a0b6904bc82b743eba0c0d234c85e2c10967d050fc98594c16660bb30619836cc950a5cc52b6285bc43de279b0ab62c23ac15d61eeb049587cac2d560afb0b3d8341c5aa27ed9046089442b98b0cb10504859c43ec2330b0bc782af4100609fb04e68daea918b1f0f2842825e4181a46990bc58212c14967d050fc98594c16a615d30b39833cc186617cb06a9933e4e50a4d4506085f5163c821fa11aab878aa9a8b0cb106708ea6c19621fff0504824243c1216f10fe2823ac2cb2092b382282bec99096e458fdc959143f1e7844ab22c32c43ef20a6f0fd78345c1a8e0c0d234c94916fa0a178b04258292c14a21f930b2982d4c2ba60c3306a98bfeaf08b0cb1050b8293c188e7184b822c32c412f20c0d234c85e2c3f16084b052587e4c18a6165305a98574c14e60c3306d98354c99f21e69177a858c4eb0a6d858b4093616719e79b0bac2c23042d822abb05c285a62f30b08ad0b9185cf4ec52164eb8c2d1a64181a178b04258292c3f26165305a98574c18660d53267c8bbd42c626a85996d9e6c2950b4a5104145ca1644620b22a942c7e3c3d421736a142c20043fe21e411584834b2990b0c7d0ffe5d2163e5a0b230fd68368ca2097885865887a543fa6) (ReplayFast.packedGroup 6 0x1f930b2982d4c12a215d306198354cd91a1680b22ec5b343c1a0b2cbc2ed0674ab3a4b9cb42edc174e3ca1f8eb82ec7cb41646441d05018580c3c060da3240e53e7680a20a8ebbcec9c2415f5579d8bbb836dc80a217b6bdcec7a3c113e4051066752e7610021e410b66913b2c73b1e2b0b9582aac12561f2b0b5582bec8bf1559d84b89da74e339459d86dd87eec12560cab04fd9a552e33b5e9d0f4a94474d2a9419db10a98a74bd3b09fb065587eece819769d8f4a8215ce23a4f1ca34ec7eac18d6092b0b55857ecd2a9729da70e91a648719629d8f4a94214c42a0afb0f7d827ec12561f2b0655878ac11d61fdb0b1d8281c13561fbb348e85a54f63a21d5042b93c762e460a4d050687d8c2b9a0b2cbd8ec5c8ca63a1f630bbe857341069531d840087934f23a09810fd085b34ca394d1d8f96823742dba0a6cb28ec2cb4112a17d4bc8ec5bc43b9a35a6b48ec200412c20c10b88ec281ca23b092b05d58fa0a823b15ed05ae859a2bc3b0d67310e9a4029c3b178b04258292cd83a1f930b2982d4c3d1215d306198354cdc99621dba42937d2843b26d126fa5f076115a1f1d0f145b0761962084b3e828594c2ca22ad0a20edafb42f9e0a4f052c9e842903b6f4d28dc85f0c2d9615cb0fc982d4c2f261fd30be996fb412de1f7917058253ab7db4ab934dc5afb63d2a4fad307682d9c2d9a6fad2e2683094b9da17a72e8a91bb415f609fb0495832ac11d61fdb0b1d8281c3e0e1fbb0b7885a54a3227aed0bbe87c4c2eea0bd4a376d90d4c4297aed8b9182bec13f6092b06558281c3f761f630f26834b2b9db09a9147d5b3b6872208fd0af6835a4551164ed849582bea89db08010fe08d69c6a4e27a7049582bec5aa160ed8f4a859d48ada090d3a7c8dcfc171e3bef383a981d4165a172d203687b3412562f410fd5826ec15f61f2b0b3d8828410061fbd2bda85d328adb43f538b6820fce0ea4e6d349c5c5b62d9a446d05968283494da178f3b36939b618024d2cbb36df8343cca530d0fc985e4c3fa63dfb1705529b616461f790bd78f7ecc5f21fd3051987e4c16a616cb0fe58bb0c4a1d446d86dd87eec12560cab063d8281c13f65ed516a8501b611d60a0728c885bc2df5b090d1b9f53eb614121e7111db55eb614b24180b3d6c7ffc3f320ca518b0982b4a35a69ad2eda9b6b4875b1fff067f8236419cd6dadb2d685ffc16be1e7f3f56596b611b2096704738579cd55969ad8fff8247c11b21666a8d6c7ffc3c1e08d905d35fab63ffe6aad056b827fc3dce0d59041798a44ee2229d523165aab6196208d904ac82d643d4e0b670bb38219c3f4e16cd05068e63cc5220b2d14ea859c41b761ef10495823ac4abd60ad8fff82a1c11b21726af96c2004115a1fa5043285a7c57be16cd0596836ec1256163b0bea5ccb6141a08bea996dfe443f9d632d8506836fa865b0cb13e7a87cb2ba5b16cd26ba82cb29a5b1f2d2be682b943d827d050536859947bf6612ca496c7ffc192e6f4d048f584b62c620a310f44933e43fa61f930f699d5d419061e90a316c7ffc79821ef112af87afc11d61eeb049585aac1b760d072a065b0b62ba60bd30be987e4c12a60b530bc58772c2fe615cb394282c5410461fc30b3287ccc3d664d8ca7e6c79447bf61630abe6db734b59a4cf90fe9830cc14661f930b2982d4c2be616cb042587f2ce3996dcd8ae982f4c2fa61f9304a982d4c2f161dcb0bf98572ce39b66cd19bf54736116634fb052c821a2fd9b1ec104e0858c43b8a4cf91a38821a2cd9b1f2d058a8599460c55acd8f28858c2d59b46990bc58212c14967d050fc98594c16a615d306198354c99f21e5128665133611760cbb049582cac140e0bbb2a06543362d0238cf3b7088e02fe9b16cd15bd82cb2de9b1f2d0591971341406160305d18329c2e3e16ad06d68279ca3727d4d0bae94412fa9b17c30b6587b2c139615cb0fc98314c12a60b530bc987f4c3de617330b5985fcc2fa616313b269b936d91a2be10b405d936b49a68690b40828d43cca7db4ad26c30042d826f3904df9dbd4129e1fa9134d821a2b89b17232306820142c0a08c705f7835c416e2166710a287d6c11b60adb049582cac19561e2b0475831ec193609fb10ea85a3c13ba638d15449ad54619e538daeda945d2c71b7f91046750e36cb1a5e8cbec6c25043ca95d8d841182f1418d14d8d8f9682c8cc66a0a6cb2c6c7cb419ca095111f09f414c60a16650536832d41286236105ba57a363e5a4f0d0b408799447c208e5264687e4c3fa6178b0ee5829b4e50a6c8d0be982d4c2b966f0cb646cd33c19614c8d865887cb42ba616cb1c678d63c2ce20c3305198594c16a6084b0fe5829b4e50a6f0d9f558bc829e1b1793174b8e01c4ca1670d970582f4c2fa6095305a985fcc2b9670d4a986c7cb42ba615f30b6582c54d21a2e0b0419828cc18a60b5304f987f2c76fd690d8f968214c67620c5306ce827cc3dc97e0d8b4099ed42cca50b4a706c292cb9aa0b530f328e1028c1b08010b3a90fd412c20a870608948363f56086b0495832ac140e1fbb2a0685f1ae81b16cd0696550362e460a0d0b9682cb4149a2eb8b406c5d748d326955284287ff43f167d050ee38f6c4d2720c7d137a8314c10a20a350f608330449d60d0b0eea87d34759543f5a68a9e6d4b5ea6ef532fa537d63e5a0cdd0f6e829b2cbeb0cb1234c85e2c10960a4b3e8287e4c2ca60b530ae9830cc1aa66d84b77ad1a643ca27d04bb7ad35d4141a172d059685934e5e95af5a23a925d4180252f4b97acaf1443a952f5865887cb4a6ea7cf5851a8f50c5b0e3b870fb28feac2be617f30fc98254c3fa6178b0ee582f4c99f2337f0f188a7542c6216710b608330413e215f112358599414da0a430f4e8d6aaa6eb0b8f05b3881bc9aea083f05068beba9aeb258b06dd5d5d62ba615f30b6582c5410461ec134bac5f142c614975bf6c961d4a2eb0b23051a8f50c5b0e3b871fd585a042be61df30bf9879943f260c5304a987f4c3b96160b0f4582f4c99f272850f188e33c1046))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ed8ba31c208441822935049b95e8cff4617f52831879c4f2395063bbda87f5c14b27322bfd1c5c8c2e5a0b2d0ee685734690157a3bdd199e8e165a09cd20365ee8e2fea73a33bda879c4a34573a38feb82964954563a3840187ff4519e6da2aed1c2964d2016da3b69198a8c3ce272a3041093f0c2fea56a320d18a4d4126e51a384ee8c3dc47ed41a38b9582aac3e5616ab0f03879ecf67956a38feb82964954629350f15824acea454aa3b991824dae5476955310a98af2c54758a331ce823f4c42a76c3149a820dc3fae17f5049b83164e64558a3a9919f90ca1462e39149a5428eee865b2305dd87eec16560cab04ed832ec3ef6086b144790f0c166d5b238b9687fc46f9a406cb991c2774d20153238bfa82084b00a09373ba193df2da4708212c029548aea471e71399e5548ead8617f506069588c3ce24fc2b491c22cc3f2609b306398802ac247178b042587e4c2ca615d30619933e418615623bba19508c1b760bbb0fdd824ac16560cab04758276c19761f7b043585bc4511e43c3056f5508e2e46172d05968778c1a261f6305039370c125670c30fd58da92ff870dbb32e1824acccf94fc38f4a82734165a0dbb05dd87eec12560b2b0655999f42f56086b1f4150f0e2c9a20f9060882fc414e94dc38b96950342c9a2d12b2e1c36ec177617bb049582cac3e560c7b047d8281c3ef60c07137a8a23c49d61622bb61d1674590156c3ac619e30cba860cb13ba18efbc9bea178b04258292c3f26165305a98574c18660d532ca1859c453aa6938bc61d82f49f5958c3ac419990cce867142b861c5c8c3d2a172d05968778c2e9a2f810495826eaee875085265e9ded2ce874d1d0bc58212c14967d050fc98594c16a615d306198354cea855d43a34e91674c73a785cbaa1c32c48a860a0917fd5150e196279b12ca1c7bc4719e5d831d095c50ebc8616cf3b888a82cd1057e43b95e85bc2bc875085265e999f4b7f277b4ab21d3c34f8856643845685c8c14b20c590b67834bc3f7a17bd0fbe82df4c8297c438f9693e0c99f27a5d0ae982f4c2fa61f9304a982d4c3b9616b30ae59ca1410d2337f11908208c173a42dca7c1c7cb43fa60a330fc982d4c116616cb0fe5821a466fe2f21394282e7449420822aec1c23042d016d83865882c8c9e0a16710b8287ba42bd21df104b4920f43f1a084d048c85a742e5a0a6306dd8204c125608fb057e59a0e19624cf91bda859c2b5070cb10664824144f7a28a90459832cc46f63b8f0fc98314c2ce209b30bd987d8466157883b05292d72b1070a0d056f5a20e196277112d4882b24719e2c7106345fc0e3ffe1f7f047f833fc15fe0c2705138255c1aae0bf70bf78217c177e0ce7360187e2413120b89045b85bc411d60aeb0f75932f412561f2b0b5582f3c15f6172b0b3d8341c12f21ffd16a889bd4195e085910ea8313cf806293504ef5a80e12720a39046485b6417520d2905dc5f00e13ba0c0d289e5b00ec77a1ef12c019100c12f208b6a201c7a843cf20c4eac01d7bf4116e1ea130018313aa0072ed506375800e104217211060826846f7a1e2b0b95822ac13be092b0f95832ac3f56081b0fcd85dec15f61e070bcd8200cf67a0abd05e78a23cf83a0a590608835842fe20bf1249e831bc781a2c0d210e82ecabdfb09d104109e9f43fca50fd06278303443aa1e2b0b9582aacc73a092b0f9585aac2c7e0afb0f03879ec146a7b3d39ac830049a5a5725234c91c94138a2d4ca87ec26a4181a6e7d06429ddf4acfa4f7d84ee8efbaeefb0801045685c8c3d2a469d20be82bec2df6092b059587f6c2c760c7b050385c1c2d2a7a3d0fe0830443faa1ff10bbe835f43ec615ed05de82e0c3fc5417db10a82f3c13ba274eb73ec31bc5be632dd26fa559f6a10a57b4b33ec31ec140e7b3cbd3ec277cdd7a0c4f149a878ac2e5608ab0555824ac3e560cab0b5587eac10361f9b0bbd82bec3c0e179b0f3d8200cf67a0abd14479f074179e0a590608835842fe20bf1249e831bc7a1a3c0d05d987e4c2f164d1cb1ded3af48b7a0c4ebedecbbd4bb7b179306a987e4c16a616cb05259d4e28b7b21d50f1585cac1556092b0f9585aac15f61e070f3d9ecf4e6796ebdb7ee8277a9d7b09a9299e85c8411421e79045b8277ce57a42bd0b785caf611d64cbd315ec24ace67942bd85049b2f4e17a163eb65ec7f3489d94cbd847582bac3dd6092b0f9585aac15f6167b06839ecf2e17b0c0d1bfd982f69bea178b04258292c3f26165305a98574c18660d5317055ecf61006735d0ffe5acf619f2098306915ccf63d2a4690a99ec2004f27a20eb0ffe5f4f63b9617cb0fc98594c11660a530425937d47eb5793d8400883acbc7a0802a49ec78e4f07a0938a89ec2c84a781613d86838b542827b0c250f128f5dabc7b1e952b1e822dcd47a20c0ab1ec27443d2a5a3d3d1edf51410015a3d949a9a8f63c56172b0555824ac3e5616ab05d587eac3c0e1e7b39ae8fa0aa87b3f871060590f61af20bb8a21ec23d418e9783d86bc85b62b07b0cc9048287f62907b1f2d0b6482b245381603d860d8216cffbb7c1d049c57f762f221e38b7eec22b413520c3d2dee82bb411ae79850b7356f76e7ba53dd06d08599ae7bb0da1047354f76fbba0da1067350f76ef3a1ffcbeeedb7741b420ba6b6eedd7741b421ea6baeed27741b1217890b7882bac3e56172b31ae527762e461e9531ae878ac2e56092b0f95826ec1b760afb05758781c100652dd0f06946442e5a1de30ba654b762e1a54dd1bf750b763e5a0b230bc58772c14da1f030531553762e46170d0b968b114165958dd86588324415223300b86ec5e4c3ee63c310b405037619620a610b30879842c8e0d4704a3824142f0a5b04bdaec5f1499f23bfb041152d7615221680b9aec22b47a621722b1aec20042d421e40beaec5c8c3d2a1fdb0b1d8281c2d2a1f630bbe82f52f2bb0d6723069afb48d321f790bc58212c18ce1f930b298574c186662f8bb2ec5c342e5a0b2d0b268e8c2f4bb163136468cd6ad4bb178b04258292cfa0a) (ReplayFast.packedGroup 6 0x1e4105e085f04c87962cb866482414e1964d1d063496a0c11660ab3062287e4c2ca61dcb05799ca143f8970cb8bc58212c3f261653045982ecc19e617cb05d482ba4e50a0d190fe25ed2e80967d15268e823741ace178b052585c343f260b530ae982ecc1aa6082130a585c9410927f8b04d38319c2c625cd30f185852e9c96414b84d39f92e549221390f388b8e29c9708010f1887c44f1060c672371836ec17761fbb049582cac19561e2b04cd8306c10b61f7b04fd8200c157a288f14fa85a04907a17610af49f0743c0a493ca025c20844e9d7f8b8692821241b12178904d385bc43c6208eb0f88824ac10361f9b0bbd82bec1006288f3fee5f62e1ace41811c77836242f1216f1047582bac3dd6092b0f9585aac15f6167b309e5862e10020c493c499b44c14220911068882c442e2208970b2b87d5c12e2749304e8859e44dbe540b39fc830842f260a5306a987e4c2ca60b530b19822cc17660cf3066585b2c18660db30be58292c99f27285268e8b26c196271d30fe88215c3c2e44cd052c9582c2f52490b0fe29542c2ce25761068c825a2aa170b230b228311414c6096904de82ba292170b230b91824143e0a0b1705319df4c10261f63315e8281aac170b230664920f42d92620b0f8285a0c14c60a4306e15882e19621fc530999302c3f0a1670a605c7d84109a1df0aa05c2c8ca9a60b172079934742f161f8b04258312c14961f9306298594c12a60b530ba987b4c2ba6163305d9833cc105608f30619836cc2f96097306a9933e4e50a0cd938799c74c13861ec3042b8785c899a0a593be994bcc2d026e330b8287d843f8a66f3053182134e20966f38b918204c148a1f6304b48281cd9a61ee8a979c32c4159217612a799848c112216710fc282ae2a9e71dd10fa0829943f6a66830fc685c143be170f386589f4149b0a5a78a079c7cb483665d430fcb90ecccf666c73042b961cc8ae615d30ee985f4c3f260c5305a985e2c3b9617330ae59ca1466fe0823040e936328ae716310f18939cc3f2617930b40976d42d820b9704349074c14b21e16a739c32c43da61e9105588dfec172e42730b4085b0483a651cd16858785a84e750b516859074c3c2d6c73842b961cc18d20a590f0b8901c83a60b96ac39c22cc2d661f9304a985e4c17a616812eda8a754172e41d30f0b82964d10567b3920382e5ca766370f063482964c3a61e16a9d9c2d047bf61e30a1d9c7cb42f8a1dc5267c9ed743fa60c330fc98594c116616cb0425831a410d21fc3040e885ba83670c0d38e98215c3c2e44cd052c9dc44efa662b3267c87f4cc5221f930564822cc18d162b3b31998a44d7265cb38f96822cc19660ab30b5987e4c18a6165304a985e4c1366080b0bc58352c3b9609d30bd985bcc2c160acb061582bcc161609cb0b409ca14dc6617050fb087f14cfa616c923e9829b412ca61330426826f4e20a59050f7485b0c2dca0969058c87e72c2670b23053185a0c14260dc2b719c32c42ce21e910628830c2cc670b230b9182b242ec20c690459832cc15661f9306298594c3b9617b305799ca14cfa61e050f828298c10261f630503824ac10361f9b0bbd82bec1006288f3e0e878e2efa70a4d0bc1821d2cfa76bd30fe251f4e3e5a17930bc59cc42d7a70b231cb889ff42bd153d38f9682c8c2ba617d30fc982d4c2f161dcb0ae59ca145d86337f04119a74e14c60a4312d05c74e181a0b9730e9c215c83a708ad2d7195034140e16070f03824ac16561f2b057d85aec2cf608030ffe85ef42bda15e50f2e964e2b9a71dd13c415b34e12560abd057d8200aa9a70cb13ca9934742dba178b0fc58212c14961f9306298594c16a615d306b9823cc18660d53317c8270c3d867d53309182a4419223d710b3887e142d717d538658829443ca21dd10b3885a041a0a1ec90fec5e54ee0a67853362987944c2a6370f24295854e17a2085722669ae4c11660cb30fc98314c2f261fd30fa9878cc2d02668305b08341499261df1053287e343f696c538618933e43fa608570fc9822ccd725785385e98254c2d664853b5c98215ae0a70a9106488215cd72608b31b8787e4c181a17d10ee89a64c172e1f972dc9d1674c8b96b9384568d7cc57c61e17048b96b8ca81a0a070f03824ac3e560afb0b3d8200c3ffa17bd11845a64e19621793046987f4c126616810b38822a42bc21f8506e082c2416ca1f4d059687bd41b76092b055d5ca4e101a0d51352e93474ac863dfb1d2d5b24e18a60d32a649c7b243e81749385f38cf7c8925649386b485862892751131d625e24ed23a1fab0435831ac8d3a50850495832ac2d561e47050387eec2bf60a59040187ff486261e0d0ae394c4c1a1a0d86a989c27442cf27c02a189c5c8c2e5a3d4105965b44eb00a61130bfa9e44c2cf20c0d25f15e44ed22671130ef35a44ee2261e7937095c44e3cf23aa4a889c31e475496113a3099584c3cf228cf3709c30dc196e173721b15584e3bce1e7914675184e19621f2d04e8859e497c60b212ea19c04c2c221e1105ab85e5c14620a350ae982f4c3f2609530bc585fcc9bea2142b809d3f8cffc617cf052c9f00affc75ae3055f9bf8e141a7be2a7f1d0f8cd7c65ae33df191f8e141a09eebdf1c2cb4139a7742b5f1d3e743e9d4be386778365c2dbe15df21b150f8e19620b2321b182a342d1a1e8d04d882ec415461ea3277185cdc754a088d0bfa85b7c13ba6ee327b188302ddc75da30ae753b8e13a262e30606960142dbd46e38596827349b855ae386dd87eec12560cab04fd999f2c5c71fff2bb182da49ec629350b6f9750c187e0a351583937d43dba178b0fc982b4c14160b4b06de821542caa1e65047053d8e3c5664ed20d155d8e2b9e0a592c0285b7c13ba4560b5b1c7eec195609fb04019ff0c3ff94363b1d182bec13f615fb0495832ac2d561e2b04758281c3f760c6b3a3182744ba865e6333d15058e3d2a1e711f415798e2fea0821149a9198cef6a78c32c415198e196258833c618efbc9bea16f104259f4143de216530619859c418a2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x822a483c7cb4181a7fc50518835542ba617d3361687e4c16a61ef30ee58572c76fd7a0784869076ab40f09dd065882c8cdb760a7105fc85fe4183e0b1f0f58836c42d4609a30606959ece9f663fb0f329ffec3f261f7306a882d0c15717ffb8ae9822cc2be616cb058a9afec18d20b412b98879d414616bfb8ee282f142c621e750fe158fee2d02179304298294c1aa61f9306298594c16a60ad30ae9857cc1416168b0b6582e2c18660c0b05259bd6c152a0acd3d7d85994442208e515405ebee3e5a0b15181f8239411c221812e7d82fb4189a1e54ae7dc5f0c10461e7534ba5d3ee180209510672955ec2cca737b23bd87e4c3da615d3045985b2c57c20a310be2877143d2208230eec831a28ef7170b06458362c196a0acd06ba5cdee146a336b17fa8aa042be609430fc985c2c1916300aaabdc7cb45ca227d116e8857cc2fe61f9304a982f4c57c217c50ee28208c10d20c69040e91f4aacf747e304009ed6c2dde0a352c288826c5b0e15f30bf987fcc3f26095305a98242c1b16178b05e987acc199a3f5b0b1796eec18026e593ddd836ec12561e2b0ef587904c0ea09cd05688351419117bbba371827bab77716810fb28b96c3e5a37d30eea82aa43d3a7a8904345b6ee19620b232d5d82a342d1a1e8d043f835fc13620bb1055187a8cfcb60c0d38f282da4cd760c3f37d6859d48d7566bb851a8ac1a8d770c3f0b669e052b5775f3b0bfa98cb4115a172327d69c2ec2e7a0cbd1d6082bec2df6092b0595823ac193616f1299685a147a9570bbb61d9afb43cca0a352f1d87c52be770801045685c8ca7b6763b249d82734165a0dbb05dd824ac16561e2b069d82aec18f60a070b838790415a21fc10efa87bd41a060ab5266d9f96a92777b5b371d85cfc146a0c0d1a4d978ee7a86299ab71dc3034480e60ecbb1dceb0415f609fb0afd824ac195616ab047587eec18d6172d0596830443fe23a48b61ddb76cd7d94c3b867582cac2d760801128882f043f825538b41dc7a541b760bbb049582cac11d609db065d85bc42c9a0d650bda55f6e3ce209cd0596836ec12560abb04fa85c246a8d53db86069b76cebb66bed3dad85cfadbb70a352eda885caebb73ac10b5f82bec13f6092b0655823ac3f7671db8b9682cb42c9a3a48a0eddf96c41425edb863d859ec9db7092b0f95836ec15d61e0705969464474916adb8fff82ffc19ae1e1f06af859fc3dfe09ff141593d6a99b70801045685c8c3ce209cd05688d51c3f8208251b398eb2c3ec60c5d05268a4ec2bd96f5b851a8f50a9eb70c0d04ee87ffcf6b62407069f5ed6e2d9a60d4adadc32c43f5208b30b5987e4c12a617930fe982f4c99f26683061882ac43ca23670a2adc59943cca3d70acadc7c44b1ba0a090b78859342d0a0ce106045f96e90b65a9b05c387e1c102e0da70624960142eee1e79292d85fd4181a545aa92ddd16c7da21dd7059095e74b5c66fe3057b5d16ec8b6545bb8898775ac8b709d105909a16af0b71fa9116885c52d0b7489b2bce5216e3e5a09a506d282e94198e16c7054b87a5c16de0d9f0f3383124b00a089f0f3c82774c7367a9b06069766ac73717f52ecd834342c6d5d9b86588274416425d43058a82a7c2be61df30bf9828d43f260c5304a987f4c1216160b05e9933e4a6821e310b38827c42be20c54bd4dcea942c6d5a9b86589026c16020c6104388321c2d0e16270f9383124b00a09c7284d879e4e1360c0d04ee9826c91375ae33df15c26e754a0986a84dc2834178d609babd68591a81371f2d05919386c140616030f018368c174617a3065385b5c13ae09e70624960142fbe791b0bfa9d2143cf2551b068687adaaa3709d10590824349039791bb70d827442cf20b2106069d214ba86481d35b191b8c137d6e1bb88987ada9c37618b0b5387a9c14ce1f67057382a1c3cf2741b0fd3932f4b5c66c1b3e0dc36242f1216f0b60dcd3aca5d54c1b86868269ae8370b69052c9e3ac151262eb0bfa89a94ddd609a70bb387a54fc960d673e8a91b8c899a0dbb05dd87eec12560b2b0655823ac2f5615eb04ed87dec13f60803055e8a23cf6d6082120f59a7ac11620a750fa889fbad3d70b9106c88319c2de20a092d41507ae115a1e950b8e83592ddd74cf9041882f442fa21fd3309187e4c9a3a08b3063482b24c52152eba37185d9ac5d758eb34759052cb9d74cf906198594c14a6084b39fc93474876578eba7b585d9ab1d71e0d3475c359cfed640eab875c5c742c460af5064a503aefa2a7d8abfb5c359cbc3a21c11f0553daef69617f53be589a941042736abdb5c7894827a164d06c891642e6d7406b06b383034134e726b2371836ec17761fbb049582cac1956099b063d8281c1836085b0fbd827ec10061ffd055e9f074511e26f5043398b2c18ce0b910b1c822c419a216d8b935c2c8c3c4a413d047c9f4542c9a0c671af985cb46d7208b322ce8204c3f260b670ee5880bc14c609bd3165501ae3fca61ab040187ff4157a414b3655830943c4a46e306dd82eec12560b2b04758266c18f60a07060d8216c3ef626f53e0e8a23c10ce62cb0633924f42f2271ab8b7882734568d61ab857d827ec12560cab0fdd9d9729d57178b04258292c3f26165305a9822cc17660db306a982ea4165208a904b49cc142d016cabb40296e4c8dc60dbb05dd85eec3f76087b049582cac3e560cab0b55823ac3bd6099b062d82aec18f608fb05038306c10b61f7b0bed827ec2db608030ffe82af4511e7c1d137a8219c49d662cb06339f0ac2f16084b0fc98594c2c660bb30619836cc2f965a2b249e858e4104a0c850b6c85bc42da2251aad15c20043e2217910f2085bc411820a0936c15f0ae10024d1d11bd9dc447eb63b8f0659972cc18a60ac90bb085ecc3c8215e905e087f043c0a15f5064a836d4c07977cb8400858941a4a172506c485e242de208eb067582bac3dd6092b059587cac2d56081b0fcd85dec15f60a5b067d85cac1736167b06838200c3ffa2d51137a82af4511e0867127582084f83a62cb0633830e42db2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa7268e85b742f161f8b04258312c3f260c530b298254c2ba608b306798332c2d9608f3061985f2c12e64cf9394285d9c8dc60dbb05dd824ac1656099b062d8281c10b65337063383364b16e1ec3225bc5e1416520cb8ac5bc22b42e4616310f18821443e22473705e18310cd40617830fc187d8c4a627ad6a39bc5c0c2d06493d04de87c14119270caa99bc2c8c120a4ed6a19bce4c42d717d378f06974defa2a0d66b69bd2f5ce52634eb349b82cd4790e499706b3564de149a1fe2b49bd7b6cf46e0d6724cb8303499ae1f9904ac82d6410ce1fa711bd8bf3c180267acbd1bc7f948ace1f9904ac82d6410ce1fa71cc788dec771e4cf90bc282ca457c63f0f0459832cc15665cb30fc98314c2ca60ac90bb0879cc3ee61dcb0bd982bcc19b27285045c99f4c14a217051ac052f5eadae0d67059a82c8c3c1a5edb22b387e6412b20b59043387e9c120a27bd11bd822cc15663b8f0fc98594c99f21dcb05799ca149daf62cb13fe87f12adaf1fe52a6b9265c99ad7ad78b918281c3e0e28caa56bc5c8c18f6167b049587cac1b761e07175c824b299af3c8706069c2eaa9af1f9904ac82d6410ce1fa7048289ef41992237b045982acc771e1f930b29933e412660d8b057982c8c2f0a0b291d9d87f14b6b61ff5054887744ecae1681386e8278451e60c13046682c228aaf1fff28cb8eaac6e0e3c87045a82c8417fe0cd70b078787c1abe1eff24cb5d95e3ba258dd04549e95a8caf09290f0c5e95e19620c91222b859c294af0d69050c5c95e140e0d07049585aac1b761eeb13f7824b298af091910175d15e19121799056887aa288af1fd3041987e4c18a608b30479821a43f520cc504ec822e2bf2f5b97055882944cd060a911eb885a042bc20dc0adcbc32c49bea16150bc58212c14961f930b2982d4c2ea60c3306a9859c4192261230f2885a0416c24c92a4cbc2774181a538ca8cbc7ffcb62e290105c98281c3c0e0d0705ff85ffc19ae160f0f0f8357c2cfe1eff04ff824ac3e5616ab06dd85cac3dd650970bfa828b43c1a1fff05ef82c8413ba538d1a93834faa12f1fff149a82f7c164209dd060693eb42de2538d069f85b345bb21e2cad8bdd29ccbce71e70bfa9145cc62f1fdf06df8a4d43c56172b049587cac1b760aeb38ed5145e3ffe5de705ef8777c11b27ee7056f9845e100208ad2f6d9ab9c8dc644cd3d03836ec177617bb0fdd824ac16561f2b0655823ac1a760abb05038276c3ef6170705bd821ac13f64fe706088790441f24cdb0b78981d417e20a750f0e8a23c87220a3ca7f3c5c8c2c9a0a4d0fb18be046ce63546adf3c22b42e460c5d0af68a4ec2c3a1f630f0985ff2bbcf1fff2af3827fc11b275daaaf3dab9c526965e78fff8203c2c1e0d0f0bbb823648b4d71e7841097b9aa3cf1f2d05918bb0cd3a57ee7846c9339abdcf1fff347385d74cdce08d934d359b9e3ffe64e73a429cb9cd34d6ae78f1593b6c2e5572e7a67382c7c3ebe0d7f0aff832c4a48a4d1ca673df96c3bbe54e7beb38a4d2c9cf1fff0bab8335c3dae7e5ab473d669c11b27f6706cb85d5c3dae45a6bfb3ddd9c2cbe1f5f22d38227aeecf7b670601877fc8b4e17debdb3d619c86ce0cef0b6f8577c7f3643b33cb350d9eccce6da6beb3c78ac1556092b0b5582bec3cf63ac122b3cdc04fcb5796786588dc3cdd4e3dfb0b18878c4719e0a510f9c82d042ce20c690fe982f146ef56667845685c8c1a060b030450820043c821e2b0b95824ac3e560dbb057587834afb6172d13f7836fa88cf0a9129e9878c2b0cf08c133d39019cbf4e0b1f0aff96e9a80cf0cef0aef96e9abf4f4fa7060f9169a9f4f08012dd3858f4cb4d67a7843f835fc8b4e16deadd3c22a4eb4e08b30b5987e4c12a61fd305e9933e4b5996da7a2d387834ebb575a78434877149f9965a798c49f96a8b4f7e5b3cd3cb9746e0159a78fff9a69e2ffe09ff215382f7aa34f53d334dc878c43f261dd918185ba9e3e5a370f1efd821a43f521e3105e282d042d021793117887e4c103a3030a153c78343ffe4ca7237187afa994f450506dd5d29e3ffe1fe505909349c3f320d590f2c8236417fe17ff066b8583c3c3e0d5f0b3f87bfc13fe082f0b578303413ba398f1ad788dec771e4cf93d2e918b453aa2fceae93c22b47fd23af2a693c7cb43ffe55c70540859243c9217e7053b87bdc3fee080f0b078243c1a1e0d0105d69f96c2eba1fa9045985acc3d661f9304a982d4c3fa61ef30ee582f4c13961ff3267c830343c6216310f88821441aa2728519bf95e7410460c430b819771c16ca1ee5051a87c5414ca0af70506913348dc60a7506dd85934149a092b069d82aec5f023acaaee3de16c146a08f723c382bdaab8f1f2d356d9fd1c134a0da5054b82dbc1b3e0a5f0b2f85d7c3ebe1e010f569216c2eba0c0d058a857cc3be617f30ff987e4c18a6095305a987f4c3b96173305e98272c3d664cf90f18858c4f73a0b6939428cdfc104640c70f9c87ea2818f1dd906145fd1e3e5a0b233ea38300c140616030f018368c174617a30b6b877fcfcb6175d06069e81c90397d478f9682c8cbe0e163d0f1e834f43f46086305ab857fc155a09ad06519f96c2eba16753d0383034d88e7c472bc38bfd4fd9a1e3f342e82f4c2d9a5de504a9923942d662bfd05575f11e2be63d3b0bf95b11e970e57870af9877cc2fe61f9306298254c2f261fd30b0587a2c17a61681267c87994719e1e3106269f632af0f1715051a9ca1a8f0f0a0d0b6697794f06a46e2a5c3d621ce50e0d55051a9a4e473960b69055f828348dc60dbb05dd824ac165608eb0af59aa1c2d021793052987e4c2ca60b3304598332c18664cf90f189656c185216832ec65aa1e3cca38cf26435ca1e3c7e685d0b6697794f06a0b2d050682afa990f349b0ef98314c2c161e8b062682152b10f15d305e987e4c12a617930f7985fcc78e62f4aaf83c32c4b40e16110f0885ec43f6217570f6b8580412027e5b0bae9241c3fea0a310ae985f4c3f260b530ee58572c46426c2d39428239485ba) (ReplayFast.packedGroup 6 0x9ed0b4b8265c1aee176f047785e7c3cbe095f05af8237c19be0b810bb68259c172608b5046c82084e9be68df0f068327ae9bf48df04cf91b8c2f761f2b04d587e82d1bf49972f965237e98be175d04cf986ac2e4646e32266836ec17761fbb049582cac19561e6b0ef58286c15360abb0503859ac2e0e086b2b2f85ff4dcbe1f630f6685bd43dea0c4304898230c10a21ed13a2b824bc57c61785059490cdadcbf172305268278c2f69565f8b9185bf4c4be1f6305269717c3f6a1f9105f883042c4bf17230f668784c2de95c5f854285e0cb26d4c5f864a82f6c2fb6092b0f9585eeccf45585f8b9187ffcb79e15f9040283014140a16050f8b8325c2cee09770fb782fbc143e161f048f85c7c3e3e0d7105b88258c1ac6166734d682e4c116a659f0506857bacb3f15ef2197831f41042519f0bae9e69cee5d519f845698dbcc83e4d1d04ee85e2c3f16084b052582bbc3f260c530b2982d4c14160a7306d98354c526a08a10f15834ac1556092b059585aac14d6081b044d8796c3eb60bdb045d836ec2ef60afb04b58586c2d360a5b0b5d833ec3cf621450b9682cb410061f8d055e9adbc3dde5c1f0f6c8b9cc3f22521f0af69f64412521e5d04ae82df4d3220b69040c832543c5e17b90f348358414ca0c5904288795412aa61230baa82a44113217290b405487e115a0b1d0b8e910f419295c1f84d79a2bc1af20b7d0f5482662c83f5b2f04569c7bc3c5e08fd05be87bbca7de0aef149a878ac15564ca7049585aac165a0bdb057d8201c3cf608030af682c74e1d553ef8658937d43dba178b0fc58212c14961f9306298594c16a615d30669830cc1aa667b6b8f7c246418b262ef0577937d42f161f8b042587e4c18a616530459829cc1b661785059482ea44b621f18b177c22b4526a08a10f15834ac1556092b059585aac3eb60dbb057d8201c12d616bb067d879ec428a172d040185de43da26b6f057e893ac12ba16230f5a857d2d6df08ad06be857b42f7a733cb1b7ddcbc526a08a10f15834ac1556092b059585aac3f56089b0fcd8796c3eb60bdb06dd82bec12d60a5b0b5d833ec3cf621450b9682cb410061f8d0fa682af490de0cf904d79a1bc18b22be30bc282ca411661f9304d9831cc3e321e6905b49ccf2d0df2aa90f17521be115a69af0f178aaa411fa0b7d04d7857b42f7a0b1d0f8e8233c3c720a591af99dc444e9e6eeb0f88822cc19660c310fc98314c3ca20a510fe9826cc3b961e330bd99b60ad35f08ad048c83164731e378f267c9a2bc3db2567731658b9ccc8ba1eef057e893ac12ba69910608832542f720d6105328214418620c911c4082f84188a752f05848aff473420932b457c22b4135e0d790f689917415fa24eb04ae857d42d6a0c94bb97c2bbc181a49970f77823f4c65d5b2f84d79acf419f20c07116188512c65f3b3b0f1750cbe2cea642f3cd387ff48a0a0afaba97c3114b85e612f0bc58292c3f260b530ba98354c99261680b097c32c415620c452e17958bc3d923e312649558be2d02179304298294c3f260c530b299cb9461aa0a7306d982d54a8695c2f8548877442d020b0936498214ac85f0aef0590900bc2eba0c0d24cb973ac9f9a79673f06500be3ffa0afb04fd824ac195608eb0fdd82cb42d9a4997186756f3e100208ad0fff933dc14920d4905a485d243e921fe7060b879dc16ee15f706078283c3c1e0b0f0b87836041ada1f6d05d3946b4172608b5041099b3c141a16f6b367d0b3c2ded46cf8bbd92b3c3ef55acf844d8326c959f092b059582eeccf4562cfa207821da859f17230f4a91b8c1b760bbb0bdd87eec10f6092b059587cac195616ab054d87f6c2c7608fb050385eac1936085b0fbd85c1c1356095b0435827ec2db61695218785d74889e0b692927821dc18b25a4f0bfe87ef43ec67a4f040c833846ce616a511998310c184608c304fc8af8c3db208b30fc9879cc3ee60cd9225b5e93e3fd20c10ad27c31f42f0a0b2934918af8aa49f1723262785bf43efa5c4f860c87a143ec54c4f8b9185ff41b321fbd19e15113e3f6e0a5926c78fd3c2ffa347b047182af4511e7d8f067b9ee3c10ee28a906cc831dc184a0c38bdc7c2c8c6be6728f0459859f43f265f54b1c7c5d0c2ef20922bec7c5b3417aa09e50fd05363e2e460c7d0b7e9523c46f63b8f267c92a3c2efa395f0fb185934130a1fe30bc1831dc4f7a08b3055987e4c2ca61dcb05799ca14a66d4a8f867b9ca3e6be617850594822cc3f260c73054c82f84f10a0c10aa47c2c8c2e4608770fbe87d8c11c635f3045982acc2d661f930b298254c3fa61dcb05798272c99f20a6304228790ce50a0dc30fe285c0c3c0a5936a187c5c8c10061ffd055e831f4c01e720f043b87df43ec60be304f187ef43f6e0a593507831dc120a0cc91454934742f16084b0fc98594c17660db311945a83e18720c2504cc5c83e2e461e95048c83164881e3c6b1447821f43f6e16633775917da881f47f7268e8af8c11661f9304d9831ccd5ed600f8b91973aca7ee1fbd0fb187df410ee3f0f268e91fde3f16084b06298594c14e60db3357b54fde2e461e951e358a23c10fa1fb70b318296493ee091922fbd8b2c15fa0c772fee8e57a93ef274f268e823742f16084b3e8287e4c2ca61e51052882ecc1b66483d2782825a42dd16af78b9182da43f7a1e690fb187df49f6e0876ae7bc200c86261ffca67bc20043ffe5c77050882444102e08970f4b8595c3eae08d7056b8275c2bae1ea705c9822d411b27e5b136f9cddc16420b9722b392dde82ee0856b9bbc22b410ae44cd20bb8dc04172e49970fcb85b34165a0dbb0fdd824ac19560a072e93827ec2cda091d17af505de18f6167b049587cac1b761e072a06559deb9d653d32233858c4d3723f9b0fc985b04116608690fd482f14a34d5c778fff9155c2d4e0da705338799c3ece0ae70b7387b9c13ce15e705c982084da6e175d3e9b9eedcba6d4fb7862c85e1416521f18b3dbcb82c142a5f96bddbc2cd4b5365edb0fcc82894124a0b2504ac82d6410ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd218fff8eaad9a4209a105ef7348617262ed104d087f7ce225d5218fff87dfc19fe0aff0b7f8309c144e095706ab82fdc2fde1fef042f8317c177e17bf0673822dc3f1232436340830d43e6a0d3504ef858fd618209dd0b918d10d7b821fb906128789411f20c6f69c0832fc104220c1040882cc43c560d2b0b95824ac16561f2b040d8226c3eb6097b057d82fac15d61e070b7883224105a1f630471be085e84308b30fc985e4c2f161dcb70109ca142cca8240fc10c22b457c627bd065782f3c48a61e19232b834743bda0bfd063e8e38bc0430b230bc58772ddf820a62ffe0c7cb4195a166513d283453df831f2d18988b9a39f830b230bc98214c14a60d530fc98314c2ca60b530b65823cc2f960a4b05319ca14108a2214e5e0c2c8c7c161793052987e4c2ca60d730b6585f2c14c672856dc06f7077d8208250410883041a56172b059587cac17d60aeb0f0385bc414121e791a2982c8c2e461f63047187a14150a0bcf063789ef4b506202f045987af4fa7a1f930531859f45cd1bec1859185c8c3cf208211060878ac2e5698c1049587cac195e0d6b0fad82bac3c0e0c590bc282ca457c67d3d0b5285bc4116616b33942828242e8a1709065f87e4c12a61f63045882e442f260c730fb985e2c139608e30f88831bc14c62671110a859f4a3f21680fc60c2bac3e56172b10c4663063c56172b049587cac3eb60aeb1f616c3063de21e7904108830410221e2b069585cac11560aab049582cac3e560cab0b55835ac13d61f9b0fad85a6c110e1e070bcd879ed22820c6f04ee832c43e5a08ad1885ac504184a1e250b988302530821f8d065fb0e0447260bcf13b98204c41e634b3065785ef4644617990af6834a42d3a0b5d0fd487c4c3d9209c90fa685a0414da353304258578475a1b1419ae9b0e04179d9141847c83214132216a50604827742e4634430458b99042db2f30112a282da43ec6277305a2832bbcc83172304a287ae44a8a1f62fd20c370c2e720bd8ed20c7cb43f520c69065487b1414da0c8318f88370c1296173904a985dcc17b182418f9682c8c196616b30f598314c12a60b530f258272c3fe60d150fb285d942d020a6d0f648320c143a27d906e1661063e5a179304298294c1aa61f9306298594c16a608b30af98592c2d9608f3061985f2c14963501394287e150f02166522ad829b43f520d4306e185764197187818f968345463e23642edc0c220c160a0dc30bec87f641a86173906d48b223a703310b49c0cf82c2f2631bb1f8d70e0619620a59048283325a30227bd10178de3cfa7a4eab0459832cc156616b30bc28d404e50a1f9306298594c12a60be10fb985ecc15e609cb6f4085824a66dd1819f05834842f261f930f69822cc1ae616917b4077a0616463133110a85d8414c609bd1e067da0614b20cc92c1e85ea419063d70d340c5e0c9e7dc681bf8185d743cf2082175408268413bdea818ff2bdc046886bc810f789400c11f209910642b2c0419c220c11be6878ab7903413d0f4a883042e421e2b069585cac11560aab049582cac3e560cab0b5582eac3f560d6b04dd82bec160e1ddb0b5d82bac3c0e1f3b0f3d8f6c42de21f5104589058d9e020b91044283534156a5be70afa73c067fe62e531c297dc065c0a97010f7c950f32e03ea010bfa832fd0602bb01315e8f76376031ef106c89400c11f20c856580cf7641256f30186b5822c441820cd1045597a441956773ec180e24042d0a0d91067088304115a1e950f15834ac2e562393049582cac3e56177d0be6835ec15f61e3b061d85ff42d2a17bd1b0882f53120308ad0f4a8f7641256089b057d883042e420d2b0b958def416561f2b05f5878ec15d6171b061d85bc42d2a1fcd0fa88a6ec2faa0c8906b482974104a2a890af67a806621608f91a218f76412561fab06b5826ec15f60b077e0089d3c179dfc018b9187a54110a16a56c00822c413220b91106085c841a9a172b1bde8d0643e560aeb0f0395afc2de1d8018fa8986fc7e1e0caed400c22b42e461fff04e8859e494fe0aa50b1283494114a5a7f327f87dfc11fe0cff057f85bfc184e095706ab82fdc2fee17ef0ff78217c18be0bbf0bdf8339c13120b890b78823ac19d60aeb0b7587bac12560b2b0f95832ac2d56089b057d8221c2cf61f1b0683982fcfe06175d1b808277c16420c0d24cb858fca9fe4cff0fb187ef4d9da17fca67fc5df42f9a2f54aa7fcb6bc179d64ff8fff831241b1217890b5387a9c1b4e0ba705338599c3cce09670fb38239c15ce16e70f738279c2bce0c870b78823ac19d60aeb0f75824ac16561f2b0b55836ec15f608870b3d8341ce2fe0b351e439bcfc1acd717f8b919159c1ace0b2124cb85d9c16ce0a0d0b66858b4149a1f630bbe8bd52b4ff0a8706248289a94ff08010fff92efc3f0208410630823c419e20a870f4387e1c3e8e16c704138289c124e0d270b938329c154e4f2930569a47417267e5b0fd585d7412560c7b22b38571c1642433ea5dfc7ffcd57e17010f808321c2d0e17870ba382b1c3f8e0c270f1382c9c114e08d905c9822d4b536509b335f586fe11fa17fd060887ef417d20ce1181185bc2ad7f17450fb159afef57e54e704e35eafe3fca611705e35aafe3ffe713f0fbf823fc19fe0aff0b7f8255c1aae0bf70bfb85fbc3fde085f062f82efc2f7e0ce721d695cfcc17f1f35069a8277c2c7e6f3f85909265a9e7f094d0ff15dcfe2f3616d8ab9fc2084c67e09df359f8a404a67d6b3f8f0387cac2e562934a99fde69cfe05633f84ee90cfe181a1f2d24cb9ca749cda3f9b0f3294c343f2617930fe987bcc3b96670cb89fc5c8c3ffe65df0646826341b1a0b8d0bc68295c3cae09f70efb877bc173e1f9f063f829fc3cfe0b7f0bbf8239c172608b51755836ec1776092b0595878ac2c760abb063d832ecffbe0b21149a87b7affbf732d149a87b7c115a0c0d2e7582774932e5677051f822fc10de29bb04578e63c3c6216310f888214410ea1ef50fc1893cacbbf0801045687ffcb0be1ea50bd287e9418ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd27055387a04d23a0b470fd5831adfc225dbd049585aac5dea15db069d82aec18f608fb0503857ece53a680d7da87234741a21e570efb85efc14fe177f6e888239b41a38351063bbf844bb7a2ef5394ebed448d32178b042598294fa0a1f930b2985a0414a215d306198e33c4481fb51a9e9939b4c5f21681270687f4c14664467054887e4c16a67b5d2b9885b2c3f9651e6c1a8e35442bae16ff0af3836fc1adefe11472885cfb1aa385510f538339c2dce0c677f08976f45dea795cc2a8e654411fe0d5716a59b00b32a3d151046b8215c162e0a0d7f089fd343f2dd151ee8885afc141a75dad0a8c231c192e09770ff785c7c2cce09af7f08857bc3dde8e518506974b3eca3fa510578825dc11de1fef0b0f87c7c1042492cfd28e49443d4e0ba704b38239c19ce16e704f38579c150ef811360d64946100208ad0f4ab4e442f4a0c650f638265c3f3e0c5f04af8237c19be096d0bb68267de722175d234c85e2c10960a4b0fc98594c16a615d306198354c99f22ef50f1887c44f1065f2d15ef836bc1aaa46e32266a5c848d9efd113be9836ec1776087b0fda8200c10fa092b059585aac2c9a08850475823ec140e17ab0b6d85bc51ec216a4f9c8d7cb410428090e9c8c7a55e922175d041ebf2458d220c170efb85fdc141e0b0f0b87b0c442dee0a0d2371836ec1776092b0595823ac3fb6163b0b8385a5410424e6d28ba833dc9c1a16cd194d85a043cca9e91058a82d954ac27d5d0b78879355d219e918bf98254c50b5ae9185ea9f5742dfa09852e2f87f8c18ee17033dae9119b8d23fa910bbf8c9abf523aa9106ab8235c2bae4b7717506aa46115a172361488240c1a060b030b7f836fc98769310e148cb52cac523ac0fe48c20043f020cf105138349c154e2ea120bb85f1be92308017c4885e043f020cf105138349c154eede0fc48fa2443cae1df7628885efbd12308017d88bfc4418820d57046b8275cfb7a5d43356687e5d01234e6d28ba7fc472e2217f7050799ca43c36091b0b7b824ac3e560a070bdd950332e2308ad0b919fc0cec52173d76f07ec46115a17230f768240c1a060b030aeb879b42dfe0dbf20c4a4c46141a57db341d8dfbb8623729d27868bbd3fa230afb5390827ebba23a5116a88b34451a220abee688fd4451a230a0d50887d446107efe110bd77544618fe0a3f7f08821bb4a2385116288d35d45d55851196a598e7443a9b9118fff85c9c15ae1e0f048f879fc3dcefb611415a8443a2231fff0fbcbf8443cdda111b5738875382230a07109891b8bfc230c0d120391a642f16084b052587e4c2ca60b530ae9830cc1aa62ef5317c69847d4220bb7540082f5c166209cd152c66847270234d8f508c2734165a329706dd62846115a17235e0885bb43dda0d03058195f6b84230d4f4108ea00582c290a0de08c7ffc1586e0110b538369c174e0a670f338259c15ce1ee704f38321da022382b7c08c36ec12561e2b04108bc3cc6ba09a706b3825e4181a460ce808c5e9d50029b60f008c2734165a0dbb05dd85eec3f76092b059587cac19561e2b0ef587f6c2c760abb047d8281c2f560c9b048d82dec10d609fb7b70bfb855bc209d175b0aa00412f20bb706238293c142e0a8f06db87a3c526a0d8f0606bb78610426f4cd6f0c22b43ffe81e1052485e1c3cee0b7706078783c161e0d6d0fb682edc17ae1e7904d082084147a1ffd0401831f43ea2c1e1152f89fecc59dc1e1c7b08322303c333d967b07fb86100208ad0fd283194131ea8010f1b87d443de9f6e18400822b43d42ace10f5287e9410ca0c65056385a5c1aee176f0bcf8797c11be1e3752b0825e42d3e082106d08327c181a0a352c2887bd410a27d05234c8c01b59c30801045685c8c3ffe1e950b4a8875414920d490ba485e1c3fce1e7705bb857dc181e1e0f058782f5cce520c3d04bc85d7410421f770606939b4a2ea0cf7152f820d42efa16fd2e2773d87214217d6c7b0c5c8c3d2a367306a287d8c18220afd0f7087ef42ff9fb618fff8793dd6c29b61ea30a4283d6c31fff54008793b96c30b230ee5828ac41fdb361a3718267ba6c30dbb05dd85eec3f76092b059587cac19560abb0503832ec16f609fb5ab082684193db5618ff2828f43ffac5610401695863b9a17d4e2b0c5c8c133e6e5f312f87d8bb2c30cb10fe9824cc6c55a96184cf85934899aa160f8b0c5c8c3ec62f4f05898d7542d49a16186c887ed382c308ad0b9187ffda8c20903068182d8c2ec60aa70aeb879b416da17ff0af3b6c8417261fe50686836fd34c233d914606698667b20b2d0f3c904f441821e2b0b95824ac3e560bab0fd587d6c1af60afb040382bac124616f1051e9058c111208033d2785a93a8c31fff6c30823c419e20a870b939a4741726520cec30c7ffd90c20b93056b8a43b90c31fff7fd0a7e84192e091f0b33834347a4a3aa5063c826bbff431e5704738cf645d559fa18fffb22842d4e1ea706d38299c3cce1f67057387b9c13ce0c873f2d85d742ece1f0d79d094bac1b76092b0b668d69be74381a10fd394bac1b760bbb0bdd87eec12560b2b0f95832ac11d608fb0bd5857ac2ed609fb0f3c82085e342413d0b78827343ea208b134f58ad1c157a367306a285ff487220afcf8d0c36442c9ac1a10f12822c411a23708e0d0c7a548b2181a1a975836ec125608010456878ac11d60d3b055d831ec2ff60a07105094bac17761fbb0595832ac2e0e09fb615085bc4139a1f510f208ad1c3f8236730f228eb2c18ba0cc2e150c20042e4616850b2696f9c68321e410fb187f0417821ecd1d656d2866fb208b0ea50c35ac2ed6092b0f95823ac140e17bb3fd16e28610021eab06b585e84178208b0e450c7ffc1a1ad0a1224982b5ba1436ae71060642863ffe16b70f9b828dc3c6e09b706c382f9c134e0b936d90822d43fca7e5b1ffd9845c166d97218fd5821ad4e43092b065587eeccf45fb21842483124134ddb218fffb4c842d6e09b7049b8269c17260b3522d374c863ffedd210f738579c1ace0b93059a82234fc95) (ReplayFast.packedGroup 6 0x170f05d382edc1726a689540087ddc13420bd6cf44e0844109e168f06c78585cb009f689b7eeaf4c506620b970fbbbdcc34d131fe56544857e4112e1e770ef7aaa2504220a8ed544d1f8d4221ca89e14487a5c16ee1f6f05cfa8a251a221e9ed144e08443d1dc289f2448220414221fe70f8b8295d29121ea10ef38303412f2851104109166329138211050b79226100208ad6db8829241a920b490ba487d242f0e0c1704bb857dc3bee0c0f0587835b43edab4f10bfab7fc419eeaa090fdbb842571e2f7090b7898af411d5f709eb84824ad99e1d70985ad823ec140e51910b9187a54177617bb0fdd821ec16561f2b065585aac10b609db065d87dec16f60c070435827ec2db60d6578b08598c130a1e4d0b52ad424181a0bd6da84c20843d420bb748f8aa424511e1e830bfe8200c18ee0afd0baea442352130d23061c98e3c2eba0c770fa2a442618f24c56f084c7a543f72fef1057c87be48d9e97217e8885bdc899a46e305dd85eec16561f2b0bd58276c16f60d65051e8200c511ec4f1053a8364454bdaa09ee0487ee4184a1e257f7882be4b59e0819067085bdc8dc60dbb0495a0fc3b81317235c78a00242de208eb067587bac12560b2b0b5587eac11361f5b06dd82bec2d360cfb068382cb4b9ee524f0608a40242ffa0d13057e640262e461fbd0ff4899043ec58009867085a14b59e0818eff8f52857be2ebf15c78aefc42de20ce10b428206411360c9b049582cac140e0bbb3fd16efc611d6092b06dd8b203d7e31fb9061287895fde20af91e4096b3c1b76081904958338507e308eb530885bc37be317230f4aafbc43f72395f2367bf4442d9accf14e7882cb412560bbb0bdd8281c16561f2b0fb18276c19760b7b0f2683595fde20af90f7ca47c6147a0803144785bdc1b220a74ff78fc8c417adbef1dc788e57c2e461e956678824ac11d60b5b0fed858ec140e16953fd182eec3f76087b0595832ac2d561f7b04fd85b6d39e21f6304c285a94181a0bd70b7b85b341b2229bb0458833443e899cf18b918598c2efa3f4ee678c7eac1b7636a50b966d3c7f6e20bb7540082f5c1042d8f0e278c5c8c3d2a1de3043e6e3c63ce28a10ec78c2b0c3cf209dd6878833dc146a6f5b1e2d8b2bba1e3172373b88f2041b7617bb049587cac140e0b7b051e8200c3ffa177d047e87d8c10ee1fbd062ca1dc3cee309fb065587eec79018771b48087edbf6e31ea148b882f5bb6e3e5710b4385d1c3f8e95716ab887de45a9621d55b98878ac2e560aab049587cac2d560afb0f03879ec10061ffd055e831f44dea40dceab8cb52dae619571c1088311bcae3e17141088293c1b6e1f8f042785a3c2c2e8970f4b8cf494754a0a790647625c7a2e220c106869ab9ba2e3cf6148b8c25e55ba1e17184d4b79c4102e167704fba344415edde71eb38b39c4630a0c0d05f3739c6181a1ea1051b87cdd90e1d671c338be9c417de1ea16c38828db0ce31e5762887e9c619620b23423885a343d1a16570fdf825fca50a1ea104bca1444187e0a3516a5adcc410427ed956388230418fa43dcd638d6144fdb21f650b6a8242c1a161f930629857cc3f168a30c238e21c43d422d4b4c38761c612f29430cc38f5cc43f72f2316438e3444166d88718fabb41c43d420be6e838c274412f2dfd0f038c22b43ffef7b106768349c13fe08ff0b7382e4c116a6fdd4d188777bef6308010fffbaec573620a4106ab82b5c3d4e0b93045a9bf752a620b96f5d8c20043ffe1f8104208258411e20cf105438289c2e4e5a7f279482e4c18221fab0435831ac12560cab0b55831ec140e1fbb0afd8ba84b9ee1e0d79188571bf3630b3506b36e6c6100208ad0fffa7ac42f4a1fa5047787e7c18be0b5f04b3822d418920b935f58b64c4193dbeb18f06b7ac6187a4c5ecf58c7ffd4d6217f70f0782e9c116a0c4905c99bf7528621f76d358c7ffd09621fe54a9887dfc19fe1fef0bdf8339d496282b171e89fc0c13120b891750a8ac62de23e730b3d60ac61a6a163f1203976f48d322ef50bc58212cfa0a1f930b29829442ba60c331925692c652027e890f03612c7a16229010f0387cac2e5688b105c9b22c643aa0ce6c458c7ffc3dce0da105ef742c63ffecd315e98afcc43dce0c491d55ae4437e63833157988359c166a6fdcd798c312475566fdd7b98e344415bdb731a7b188753ae6341897fe8958a43ffa21d50f90878ac1a56172b055593d8c12560b2b0f9585aac3eb6175b0f03879ecea4626f52fe260cc611cead310f6f6f4c63ffe091f0b3382bbd5a633aab37ee734c63ffe0cff06738277c3e6a6ebcca98c7ffdb2621eff0f73831250c61f9318496ae4c62e8a2070ec98c2e4de4621ea705d38599c12ce08e705738579d4262e131d40085e9b42631f5943189f06c11d60aeb0f75824ac3e5616ab057d859ec1a0e2ea13edeb18c4790e2d5105b3718c6146ae230c318e50c4186a92311e43768c750022086cd18c7ffc13fe08ff791885b9b146346991fd57c8c6189208b54a18748c6130a2eb8c918df6f5c4635851661891a642f16084b3e8287e4c2ca615d30619bd0c398635175060090cb3e8636a8506586d0c63ef2fe110633650c63e5a1fff6fe885eb42c7a09270fab8303c143e1e5f063f87bfc2bfe1f7f0573823641726bfd1401887de5ba218031bb7a82afbffa3258b0fd56ff4750020a4eefe8c7ffdc7a229010f0387cac2e56c7d1062f82e4c16bd97d18fff85ffc172616fee3e8f2f4417260a2706ab85fdc19ce21d555e8ea004189dcbd18fff85c9c15ae1e0f0f7388755d6c1e3d18fffab7442ffe0b5f04ff833fc3dceeb610bacae4435ba3c9d154008213c2d1e161705238593c131e316106278353c176e094f06069f6f4f08a240735f6727463eb20ac30606bd9443ef2fed1062f8237c1b5efe112f967fb463e5a0b2350a8b4b4418060a030b018780c194e09d7058782dfc3bfe0aff04f3825bc95727eb9428882cfc146ab2d105109a1a42eba7484d968d87e49039d2d18400b23442f021f81067882a1c144e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0198456823ac19d60aeb049582cac3e560d6b0fcd8296c110e0b9b0b3d87c4ddd520821062187d0c2db215ed15f1877b5f1520c670fc182e441471ebe98f1585cac12561f2b06b582bad5bd1d3e98b91b37a43ec60a4d0496836ec2f76092b0f95823ac2ed6ade9eaf485bc39bd30a07392b824ac1ad6d5e98512b7ba32bd317234a9482894124a0b594cf48293582221f62ccf4c5cb41b760bbb0bdd824ac16561f2b0f15823ac2f5615eb0bb5884e5ddd216f16f74c27353dd31f5172547bba61b22c1a0d774c2364116a9728c774d82b49e529728db74d3ca4144dd6e9be8a879e42ecea5690f78859341b22fce9040085c8d7142cce9049582f04140e08b10bb587cac19b617bb0b52b48c41259fce985c2820941042f4e904588234599d308011028ae283e9d308ad0b91835ac16d6176b0fb5824ac16561f2b0655831ec140e17ab0af585c1c19b617bb06d5830258342092d0bd0a40243e9a1713046087d8c11c6a6810ff18319c2e060d830af685a75e8428b690fc9835cc2d969b69063487b15d6d19b699bc687cb3d6d30c690fd482f15f4818b69859185e2c3b96e02139428298dff82166504e48790db4820c690fd4b2d843d961dc50f6282b5418a6d96105b982ce417b1a569e5d4820955f5208217dd485c8c3d2a08b10f8882e4418ceea69061685c4c111216f10475833ac3dd6092b059585aac1756081b044d82c1c2eb60d07057087d8df4d23a6f1017834e412321f44fd34c7ef43fc61e1906c1824a3d4d30801613485d142de208eb0675824ac16561eab06ddb7ea384d308010b91bc1a41b760bbb049582cac3c5608eb055d8281c2e0e1e410b7887d8c11821fc1050483514149a1ef5043382ed455663a9127828e9bbe0d308010b91824b4149a1f6305038581c12560b2b0f55b7ea62d7617a10fe0bd2a35f53172306b585dac12561f2b04758281c2f7616f104e6be4c30f53207104967eea62e1209310b78823ac1256b8a0d5d4c220c6f91cba98400bbca42d4ad4a90b78823ac19d60aeb0f75824ac16561f2b0b55835ac1b760afb0b4d85aec2e560d070410a5aa413fa37d9040085c8c11621f1105c88790418ce08c10be087f042f32f4a9043387b3457c62ab30fb1822cc3d0a1f931d3785e4ce731eea984008334411620b910f2082b642f8209b8cb54c2085b55209315c5071aa63dfa1f7d252b7eaa6185a0cf50fda76aa610021723045887c4417221e410633823043f82f4a90fa687b343ec608e305f187a1417fa3a6f063e880bc51e2739915597d2a6125a09b50f7a752a63ea209cd5254792a7e15208b0d254fc2a41162329706b57e2a6116616b30fc98254c3b96e02104e59ca1453e1f0a984008ad1c12561eab06dd85e84125a1fc104da832243dea26cb0bf57bca63eb6af298495823ace3558f298fff827fc11fe08b50b7365ca6115a1fff4a94823b419da0aed0b1e8789c1a4e1757046b8203c183e165f043f827fc11fe16e705c98312475820afb0495878ad1a52164f540088304156d8d298f509bf74156ef8c90eef654a78c520aa52d3fa44a42dfe0d570bfb87fbc18be17bf0673bbf24fe06322b04c482e25456191298fff831241092fb210b538369c14ce1e6704b387d9c3dce09e70af38321dc2626fdd06b38303412f2d930e314eb5253792efc97de4a5f251f920b934e14b48a412ee08ef410885a3ba453c2297e148265d98520966e114c305d98520ba6fe14e0845a02216176614670a63bee1f9f41088213b985308016014b90a42c82a68904d0b1f23c85308010456b40a42f4a1fa50632825b42eda88290686aa5851c9188298686ae3c57312b360e814e9a250422e9710446b1f238053afc967b0aa004131ea6892c02b1f23df93abd173e46bf26176ea80105eb63f2610021f810420a0844148d97c98fffa9f23cf9317f743c469f263c1e9388e3e4c7ddd04220d8efde4c22b42dda1eed610866f277b921ea5056387b1c2d2e099706bb85dbc2f3e08df066f8259c3d42ed490f1b6f72610021fff776487e0418c208f1067882a1c3d0e1f870fa385b1c104e0a27049385c9c154e691d05c987eac10d60c6b0495832ac2d560c7b050387eec2bf62ea12e7b878342b8ef8c90f508361bdd931fff43a4a7d25999216a70f538369c174e0a670b338799c3ece08e7057387b9c2bce0c8737ee8359d59922f0f0f1585cac1556092b0f9585aac1b760afb0f03879ec5d420d0d2e7b6b327f19209a6e664c7ffd919208a70f6b8343c163e1f5f06bf857fd719217fefc64c274522e1b8c98f50826dd51921fe548b86a3261b421fdee464ee444dfbaa6890b6f8271c2eee0cef06cb85f7c113e0b970f50bb524126d9f49857f85bfc184e095706ab82fdc2fde085f05df8339c3d42ed49045b61d26520297d10f0387cac2e568b4906ab85fdd91618b498fff82e4c17fe0b27066b82b5c2c1e1e1f06af859fc3dce1ea10b5bbb52612f2b9b0d6a4c20043ffe17f573c4ac1257292164104238783c2e1e0ba705c9bc12372931fff44a487b9c3d4216b70606a22c312930801045682e4dcc9217a50fd287b1c132e08ef0fcf8337c12ceae496f588327b5c931ea10606878db1c9316f10475824ac1b764dc304cf79927449208f1067882a1c154e691d0fd5821ac18d6092b065585aac18f60a070fdd857ec5d425cf6d124fe1242d4e1ea706d38299c2cce1e67047382b9c13ce15e706439bf741ace0c0d04d382be41586f81129757e1262e46f04905b185d8c2bae1ea104db83034c62df049d344bda23609316ff06138289c12ae0d5705fb85fdc2fde085f062f82efc19ce1ea1045ba5e2452026b3f6c388277b2f130c0d669879e275312fb8955e8a1e27aa420c4efdc4e4e241726f3890f638265c11de1f9f61c48259be71382110bd38291db31193898fff85ffc16befb60e1c4c2004115ad9890bd287e9418ca0cdf04b685db4131ea8010f1baa58566c20dbb0495823ac2de2b8f15cc4c7be5a6c1d989c1088353d4d129e88d4c4c20043ffe1641042385fdc3c1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f67067387b9c13ce0c87723cba9e41a1ad698c6bcf25e552f2e97942bcbbf25c8f2aee9633cba9e30af3d87964bcba5e512f20aa54c3c7a5e72f320d56d4bcee9e42fedc979c55c85bfb12f3de79577487cd415fe0c2704ab82fdc2fde085f05dfacee413bdde798fff82ffc164e0cd70b078787c1abe167f067f8eaadd4f20d0d5a3c719e63ffeeb6115ecb3d8374f31fff0f07abba4174dea798fffb61e56f720ca505c9a5ca417fe0b27066b8583c3c1e1e1f048f8357c2cfe1e7f04ff87b9c7556b47904e8a8ae368f31fff0b5ba4ee5b461e479ec3c82a94114a0c494b9485b9d30f1d879eb5c8317b30f31fff503ca2ae4189208491b8385a9c1b4e0a670f33b4ae340f30aff0b7f8309c12ae0bf70bf78217c177e0ce777e4b34c43f12d3b8dbdce8ee411fe0aff0b7f8309c144e095705fb85fbc10be0c5f05df8339c875aefc96698acee63d42d3b9845ba4ee612f20c0d703868ee63ffe8ee94bcca2ae5ad72a6b90fdc82c952e528f291b838f21dcb72aee90f3fa46e3cb731fff0b538369c14ce1e67057387b9c13ce0c87059a8359da37209a75a18b68c3a37309d14f9c646e63ffeaee91d5582ffc164e0cd70b078783c3c3e091f06af87bfd6d72a2b90b5b6dae7a222eb60eb5cc7ffc16beaee904b369ae7b5720ba70b338239c2dcecf98ed5cc7ffd5dd21e0f048f827fd1f318ab98fff85ffd5dd215e6e95cc7b9c13ce0c876b4c68ae63fca1fff0f5f8a43d1f320b250612878952e5217215c5c834c43ea284b97c6085bc5d072f2390400612e61002164d18106e2e64a2290b91d84824ac1b76092d1060859341a56202b0b78642e610020c2d04e685bc41b22205104f58204418119f398f9682c8c3ffe16a706d382e9c14ce16670f338259c3ece08e7057385b9c3dce09e70af38321c1726cf990fdc82c94184a1e25057c87be416f208f94b948821c18ce0c351e4382cd5b64209dd4d0885d9d10720851069887d4411a29e391f05834842f260d5367e087e4c16a61f2305498220c160a1ed30b65820ac1496cbc106e185a441a86084d17ec678e63e5a9a39045985acd93b21f9304a987d9411521f730bc58352c3b9609cb7fe08cfc414d99a3984008af8c10cefc390616bc8e619ea2051045687a543db608bb7d54895e410e9fc39845685c8ce4aee8390b78823ac19d6092b0595836ec2c36169b0443824b457e21f630fbe85e643e260b5d0f547a0e61002164d1318824b3107308017bac87bc42c9a0d910410a6f64125a0dbb0bdd824ac3e560a9b069d82aec2ff609ab0bd0823042f821fc164ec8eb2c57c608670bcc87df416fa0cc2cdecc20043e9a1ecd456c824ac3d560bab04f582c1c1812eee906b085e84118217c164ec8af8c10ce99d9053d92b5c165608e30fde87f8c2d3617030bcc831f451e216810f64a7d6333b31723756c8b85d03b1c9d98459bd0843f260a930bc985e2c3b9616810f32a090303b308ad05918af8c10ce9cd90bcc87c8c11060b05063e82df42bda1ded17348b1cc3f261ed306b985b2c2d221ec975b47ab66115a08e30fdeb836315b308010b91878ac15360c7b050387d8c11c6f42115f18219c3c829cd9840087cb4115a08c10be085e6418fa0b7d1478857b42d021ded0f64b80843f520c690fc9832a4178a1ec506b985b2c14daeb690b618f423c1b31fe37a1085c0c1b0615ed0b4ea6da53eb30c69066287b1516d21f9377cc7dd661042e35951ac878ac1a56172b0555824ac16561f2b0b5582eac11360afb044382bac2e361e070f3d8e92542b1e359d794836eb46b317230f4ab49642de208eb067582bac2dd61eeb049582cac3e560cab0b5582eac1036089b057d82c1c110e167b0f8d8341d42b20c2d0f6687d8c11c6f42113de8e9bc15c2fa68d0acc22b42e461e95049687e3457e21f63652c8e9bdf4b208670fbe87c4c3e8615ed0bde82ff415c20d1d0f0c7e9663d2a091915f1835a464460ae10b0c729666be609057a1082a4d5751d259850482734125a2bf14fcc87cac2e761ebb0b3d8ad1c1256d4590fd38d7ccb50609bd7a1075166100208ad0b9187a541756089b0f2082b842f821fc106448eb2c17d61feb0595832ac163616070f4d87d8c3e861e130af685e642f7a6492cfccc5fac1911ef9986b985b2dd6d1cf99e3cc85d9b1f331fff5774879fd8f321ebecbccc7ffc15aeaee90f5371e663ffef199577482ffc164e0cd70b078787c1abe167f7ecc85addd6c209790bacb81c52e520c0d1d557f667bb3223d906b57766641821e2b069585cac12560b2b0f9587b6c11760dbb05f582bac3c0e6ae70b9aa6665513216f0ccccc5c8c139a1f510496ae4c41911f1998b9187ffc2d4e0da705338799c3ece0ae70f738279c190ed6995d4cb34645d421e7b0b5582aac5e1dd69984d3b84c412f21f597038a5ca4181af9b0dd4ceb4643eb29729059aaca641ad6092b0f158bc3b65332f0f0f15834ac2e5608ab0555824ac16561f2b065585aac17561e1b044d87e6c1ab61f5b0f6d822ec1b760afb044382bac2e361e070bcd879ed7e32a8998b2683644125a08b10f6685c8c3d2a1f637d54833d41aca0d83043a6fc662e461e950b7882b85ee3217450444a1ea3ee3317230b52bcc658e321f6304e68e8eb8e3317230b318892c1b0a1f8305c8858a4116216390ba885b63e63308ad0b9187a143ec60bcd6e8c87c4c17fa17bd0bf490473ba3308ad04be8d0ed8d51ad198b91b34662f4e1e795b0ca54a52bd20a25049282d642cc699e90b26bb86522321e2b0b95824ac3e560dbb057582cb4179a16f0c88ce846442720d66d08cc7f948dc61ecd06dd824ac11d69ee90b787b8661ad6176b049587cac5f022b5adb0cc30d4790e0b3506b39f455add20a2504928256416b215fd0efe8219dd832164d06c8b706412561e2b5e0c82dac165617ab0af5bbba37833b4a1040077066175609eb60d07b0662e46a81904e687b342de208eb0f75824ac2d560b07068387d8c104208e32e2f8af8de8420c66d40cf4fa5d7d2d0190b7887d454951) (ReplayFast.packedGroup 1 0xeb7904528329462c243ad5bdc826a550024c1b0fffbade4114a0ca518b090eb56f7209a95400abba47275eb79cb94a3ca56dd21fff64bcba5e51af216a706d38299c3cce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 84, 96, 121, 132, 137, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 137 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h55, h65, h77, h84, h96, h121, h132, h137, h142, h155, h193, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem Packed313Bank.L0Proof : Packed313Bank.R0.H1 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b68 : assign p 68 = true := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7170317408ba085c005d0fcec1f380f3a1b9d05ce01cee1d9c0d9d02ce866702676019c1e9d074e81a706a7782a700a74393a0c9c049d044ec01383e3a0f1d038e0d8ee0b1c031d0e8e834701476091c011d0f0e838701877c3438143a021d0e0e060e81076081c001d0ff683fb01fb70df605f680fb43bd81bdb02f60cf6827b403d83ddbc1dd80dda1aed05760176873b60cec04ed0476803b07db707b603b686db416d806db0eb606b6815b412d802dbf0f360736819b434d814da026d871b031b408da086c006dc3f581f5a07ad0dd605d6c07583b5a0dad02d60cd6f00d60f5687ff40d58355a0aad80ab072b4195a04ac1f2dc1e580e5a1b2d05960196c3a581a5a052d04960096f878b018b4345a0a2c022d0e16c1858085a082d00160fe6e0fcc07cd0de682f300f361dcc0dcd02e6867302737807307b341d9a06cc1acd0566c0598399a0ccd02660466e00cc1f4d07a681d306d360b4c034d0ea6835301537f04a600a6879341c980c9a1a4d829300934389a0c4c044dc10981ffa004d03fe0fc6c1f180f1a1b8d05c601c6f0ec602c6866341318031a1e8d83a301a34351a0a8c028dc3918191a048d04460046c3e181e1a070d0d860586f80c3074341a1a050c090d0086c3c181c1a060d0d060506e020c1c0d0dfe830301036080c000d0ffa83fd01fd786fd02fd407ea1df40df502fac33e813ea01f50f7a077ae06f41af5057a80bd073d60cf404f5047a803d07dd7e0f7407750dba82dd00dd43aeb06ba02ba825d402e83ceb839d019d434ea0a740275871d031d408ea08740075e1fb40fb503da86ed02ed4076b0eda06da816d43368136b806d07ad41d6a06b41ab582ad00ad4396a0cb404b5f045a005a87cd41e680e6a1b3582cd00cd43a6a0d340535c1268026a1e35071a031ac3468146a02350e1a061af021a041a800d43fa81fab0dea05ea80f5417f807fb8775077f41baa05d40dfd86750275403aa1ed40ed5fe06d41ad5056a80b50735419ab026a046a803543ea81eab817f01d5436aa0b5403558755035540aaa095419fde01541e55072a8195027f434ab052a0e2a8115400a83f2b81e502e54072a1d940595866502654032a1e940e95f034a0d4a82a54052803fa1c958325002543e2a0f140715c3628162a1d15068a0f7ec0a28122a0efd008a0f0af070a030a828540df8042a1afd870503054082a0afc0815c00283fca0fe503f20df2c17c807ca1de506f202f2fc33c813ca02fd00f20f7283b9606e402e50e728339013970e7e067e8239401c83ecb027e047e803f416c806cbc3ac81aca056504b200b2879960e6406650d32829907df701320e328319408c810cb00320fd283e940f48374be0ba403a50ed2836901694334b04d200d283df43d481d4b81a906a94154a02a41ca5832901294114a00a41f25e0f2407250d9282c900c943a4b069202928249402483c4b838901894344a0a240225870903094084a08240025fc3f881f8a07c50de205e280f161dc40dc502e28271007170f62076281b143588158b01620e62833140988118bc01883e8a0f4503a205a280d161d440d4502a28251005170f2207228191434880efb0dbe05228091416f8388be0c44084501be801107e141f0b03c20dc282e1407083b0b836101614330a09840185875f07a141d0a06841a85e0a8402850e42832101214110b00420f82835f41e080e0b86c102c14060a1d040d058141024140afa01041e05f8381025f40c0a1a040a050102c3808180a040504020002e0ff807f90dfc82fe00fe61df80df902fc867e027e7807e07be41df206f81af9057cc05f039f2017d047c0f3ee1f780f7903bc86de02de603781d7906bc815e025e7c02f03cf20e79073e033e869f61a780a79013c871e031e7023c043c829f400f004fb0fdc07dc86ee438f80773c18f808fa1db906dc02dcc3370137201b90f5c075ce06b81ab9055c80ae072e60cb804b9045c802e021f7fc00f80e721b39059c019c874e61fbc0d39029c824e004e70f1c071c818e434701473011c0e1c83ef418700873c107000721fd907ec03ec86f660bd81dd906ec81760676704ec00ec87b641db00f7b036c0dde82ef4077835b3e0ad802d90ede836f0736419b3026c046c803643eb01eb381d606d6416b2035805bd8756066f41ab205580959e01581e59072c81960696414b3012c0e2c8316408b010b38016026f43f320f98079986e602e6407321d980d99f816606664133201981e99074cc0d3035320a990e4c064ce049808990f8c83c606c660b1803190e8c8346014678246004643c320e1806190d0cc143004321c19060c020ce081800190ff483fa01fa60be801bd0f5e877a037a7c0bd033d209e900f4077481ba61ae80ae90174873a03af70674027487da41ed00ed30db405b480da43ad01ad3c0ad012d201690f340734819a61a680a690134871a031a702340434801a43f500d7b07d403d486ea41750357bf80ea076a41b5205a819a904d4c0350157a02bd0e5e0754e1aa80aa90154872a032a604a808a9005487ca03ca781ca06ca4197a04bc1d290494c02503c520e2903140d14e0a2802290e14830a010a6082808bd001487f203f27c0f9037920bc901e40ee48372605c819c904e4807201b270d64056480b243990199302640464803243e901e93c0e9036920b4901a4005e87cf60f3c073d0ea481520252700a40f24839240c90367b059e019e8092438901893f02240e9e8212400901a7a1f8983e201e2437120b880389c3b101b120589029e0cc4c12781312013d00c40f44f0744034486a24151005121c89832201224111200881f09c1e100e121b0905840184c3a101a12050904840f1ef8042078241c1206081a090504c041038120c0902040404e00081ff107f881fc06fc60bf003f10ef8837c017c7867c027c403e21ef00ef181bc06bc415e202f01cf1c19e009e208f100780fb8c1ee00ee21b7105b801b8ff0eb802b8825c402e03ce20e71819c069c414e202701c71c18e010e2007107d803d8c3760176203b10ed806d8f071e02d8818f4336003621a3d86ac02ac405621cb00cb1c0960116200b10f980798c0e6036620b310198051ef874c034c40a62093001310f18c1c600c620a3101180e18e0c3004310418800c07f4607d01bd105e880f4077478374008f40ba219d01c3d0f68c1da00da21ad105680168e1cd00cd102688234003461f500f5103a8830f06d47e043c0b51041e800f075441aa302a804a8805443ca01ca381940694414a202501fdd8714031441fba07dc1bdde04500bdd01ee801407e441f2303c80dc882e4407203bbb8764037740bba19dc09dd807707b741b2205901991f04c800c887a441d200d220edd86a402a4405221c9006ddc19200922089100480f88c1e200e221b1105880188f0e88068881444122002221e1183840184434220a100211c38201822041104080008c3fc01fc207e10df005f0fe03e01de106f081780678413c300f00f7083b840dc035c382b800b8439c21adc0add83380138411c200e01f61e0f601b6105b080d80758405bb06b00e6e8158412c002c38798039840cc21a600a6180980718418c204600861f00300fd083e8419b809ba07a18237003743eba1da005a1c3340134201a10f500750c0d4035420aa101500e50f07ae045087c841e400e42075d86d706c84164203201d21c1a400a420921009005aec1c400c421a2105100110fc384006ba0c2102100410800861fc00fc103e086f002f0701e00ee0875741ab81b8302ae04ae8057433801383c03801d8206c10d60056080b061cc00cc102608230003070fa007a081d043680168301a002208210400803f03e0f8007810dc08797039740cbb0d2e02c0866041300030387a003a040d021a800a8180a00720419020a5c025de04800881004087c003c0607001b01068081400240700800f0086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a51614c5f6c6e62083a9214c28a43d7138298ffd8af0418d1302984e282c8a405339e112644ff2616a61f93041582c8a4f93082b0b914ef2610560a2b05a985b4c1aa60d0b1f644d7263f66167305a98274c1aa60b0b1f64cdd2419012ec98fbc8edc26d931f0d048749b263e1a088d0aef4ab2616a6094a9964c2acc3e6122c985a9822ca7993167304e982c2a699308651b5049326115a09a30f018580c3efa0cfd1fb04bd26689208729ba4c7f0411ca1f149da4c354c11a60b530669820ac1a562b609aa4c7c345091254985a9820aa7293089d05764a526115a09a31cf08780c2c061f7d057687ef4123a1ee3053482a1c58931eab0f4d4d1263ea60b729224cb04413e538498fa9821ca50930d610bf34c1261ac220498fb58ee2417560b910af5857427713080105b58ce263d5623898b5587e027b1308b10ec88e6226b13093506b28345273131fff10c48d6c419fd21899ad889a227d1317950bb58aec411d52689847f8b50465112a89868682442651316ab05358246c15360d7b0afd82a1c52020d610bb587dac11d60ceb0ad582eac3f560c6b0b75857ac18760c070b68857445fe21e030b018e024100208ad04d187fc43c8a1ee30fde82bb414ba0c5d1204c77043f01380984d185fc43d2608a50f0987b8a5fe309a306868b7c4105a17f10f71822942e0a091096f8c20046be31f81045687fc4108a1e4505228cbc43b820be50bce8ebc615da15fd13184cbc6115a1f9d0b944f3c6115a179d0ff24d3c63e960c6c9278c582c16160b5304e98354c2ce60c810fe089dc6179215a89db8c7ffc4b6208b11f38823fc19fe357198b8835824ae308fb0fc0831ac10d5317185b58b4c47e613e7184d185e546b621df105f88358416d6176b047587aac2b561fab0543821ec18761e7b1480834b4165a08a5048989682576315ab0fd5821ec3cf6174d06964d6c63e1a253092d8c7ffc7a6229011b58823fc19fe2eb19f98835826d632ac10fd8835843ed608eb05d587eac2bd61e7b0f868ccc271630c6b050d87ec261633d311480482c6574208009f98c2dac3ed637318f5582eac1af6159b15184ccc63ba20d710b964f4c65a820a869698cc284520135318fc985d8a4a6315d11c98c81842bd5293184568580c186a0a030ff685e741a7926318ff68280a74631f530f954a8c673c20c691ac0829a2786329610b3d4b0c63e5a1753056987b4c3ea616d304e987e2c17161f4b0f5a831b41586097499e8c200418d21e290fc04b7462bc208d09ae8c5f0419221f509ce8c7cb44a221f150be08308419020d53046987b4c16a60cd304e9820ac1a561f4b1a70493463e5a1e2b069582d4c19a608cb05a5831b43b7a17ec9da8c2eac3b561f8099a8c20043ce21f810b6885aac4aa31eab0f754e546115a17a90ee0828742f3a0aec9728c22b4134617950458877341ac20b6b0bb5823ac3d5615ab0fd585cec117615fb0543821ec18761e7b05ca8a404165a0835051a834b4151a0c5d0ba687d8c122609fd1f48c291411492e918ade87f8a6d230b611348c57ac17561f6a9548c7cb43f1627110fa98237416ba0d4b06364e2463ffe3f110fac83364199d3f118fff8305c11b20d669388c5e2c3f160b530fa9820ac12562b611a88c7e4c164525118f9687a8c2c160d0b05a985b4c12961e2b05158ad843b4624e09908c2d7418d92211869185b4c14552c118fa9830aa682309830636490463eaa0d15064587d4c3c1520118b468c1842d292fe186b082cb411d63be18fd5879ea57c30b2d19f0c59ec3cf60bab0fd5857ac11d637a09cf0c22b42bba083d0576487863e5a16dd0b3c834542c160d0b05a985b4c12961e2b05158d38656c224e18fc982c8c2e460ac31070c5a0c18d93f618f718bd863f7a0aec9bb0c264c114927619b30822b276c31fc90b604ad863e5a1ea312b085d8c1a060b030691495862f2608c305914a586175615ea98b0c2d7442c308dd06364f9861026161d0b3e4d9862fba1edd05764e98667820d729530c22b42f2a1e651e30c7874183a1e029a30c5654132a1e1d062e82bb260c30b3b1030c2eac3ed60d6097d0c79c45b4137a18ee8879c416c13ba18fd88ae863f02081b05d5876aa7b430bab059d4b6862ee21fb49ad0c2d4c1ae525a1854685d3273430d7b0bbd87aac17560c7b1f10834b26d431fc1064049a862b5609ba9d50c280c2c061fed0b3e48a8619023ca186368b2863da609d30fa5492863cd20ce89c50c268c528233209850c7aac150d20a18522857f27e430a590f4c4bc8618520c809b90c22b413460abd0b5e8280a6643179505b587eec16c217710ba64948617a21fff068f859fc3e6121218f5585faa7c4309a3040d87a1c5f01262186a687b8a7443172d0f018580c444316130f4987b8a5843160b0f0582d4c3ea6168b0645827543caa1e7d18604df062b2608a493e0c2df42fa93bc1842482ba257830bab0acd4cf0616a608f291e0c2f4415ee160f0f984d7062d1625c185a98582a738309a30ae6827343f620d4d0bb887b8c16c2308105434ab065a8217ea9960c7b4c190122c186408274c3da52cc184d185fac150e1fb11460c2f343dc530c184de8280a41830c070635833ac1ac1374185e882e5c19ae1f3095a0c2f4411ce1de70f984f5061af62d418f558d50616d60d6092a0c7e9416ca214094a0c7aac150e1ee290a0c2f443e5a2a410f9887efc12fe0c6c9520c7cb4143e171f06364f106115a089d05b282bb42faa1fed0f3e8280a40831f0d1fc0c7b3416592f818f71835343f61278185e8827bc147e1f3099c0c22b43fba09dd05764b606126a17149ac0c20042d560d7b0fc0822b41a520d610576833ac123a0c6b06038780a650308010456878a412521f810576821ac18d608fa9840c7aac16d520818fd5823ac1ac12f0185e887ffc1a3e0b5f0b3f8cc0619021f3104698334c1565350185e88207c177e1f309480c268c3ffe2201047f833fc2dfe0c1f0bdf8214c14a61ee29100c268c3ffe0c530b298254c2ffe0b1f0f3f827fc3dc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee298eac9154102e335504e68eb54129a15e69d6ac268c2e5a0c7b053d879ec3d5615ab0fd5835ec150e0d6b0f0d82e1c100e1ee30af3828445caa08f099aac2004165a0c7b0b3d87aac175616ab0af58579c142224949f2ac94941a852e558bca8b8542b4126558fd9829cc16a616d30f15828ac58ab17631a2ac5e4c2e4524559b228e156165a172d06a68253453293f9586b8827347c420bab0af582cec2ef625a491cacd9142e5a0d710bb883534129a369494cac8304664237210f5585fac738136959d4a820024d2b2e9106364ea5666420b610f5587dac2d560bab0af5892563da2389585c887e02512b1fff1d8a8305a412b094d1f8acd9142e592f158661856f42ec527158546826fa762b1f0d1b2287ffc2e5a094d04df4b456126a3f649a8ac2cb418f61eab148ac5fac12361ff10fd84f85642420c7a970ac22b418fa0d1305018780c103a22158ece82bb2782b1e230eec857642ce20ab91a8082fcc3ea60cb29ff2c7cb412961ecb063685b0c16ca2a4499f2c30143cb217890ed487ecc10e60b530fa9879cc16e63ee58f3482ba25dcb1e590bc482ef43b521fe31d18821ca45cb1f2d0fff87e94142a0c6d06a587d4c3d160bcb13e04fd9652ca1f930f4185c8c10560a2b05a985b4c1aa60d0b1ab2c325468d2086506404a5963e5a1ea31cb48330c2d8617630f15834ac16a60cd30b0582d2c58cb0c951a32c7e9418d924658ae687ec270cb09a30fff89d143ff20c1f048f82c7c193e08e306718339c3e1a2b249ed2c95c467012da584ca8f6843ed525a58f688ce042dea099498d2c358410020b6b0bb587dac11d60ceb0f55856ac17561fab0635835ec10f615eb059d879ec180e33810b9682654708a09c10f684ac96604a0d6105b587aac2d56352585c88e0924a4b161d040e8780a524b08ad043e8780c143a1e189712c7cb41aa61ed305a98274c3f661f4b0f548292418d934258f55890962d5638258fc082002504b08fd05764c0961002179506b082dac2ed61f6b0475833ac3d5615ab05d587eac18d616ab053582a6c2cb61dbb06bd857ec3c0e087b0af5879ec180e1ed10b96881042e9a15b50fc08ad643b321f99047e857043f861df493a2c7ffc7a8a09ff040b88d16418237209ea2c7ffc428a17ff067f8305c3e1a30851b2c48516588a16ff19228585a6c8b20810f3d499163fb20ac50f114a9161052159c9922c7c34610a2ac11d2c4b116510a3b850bf34911617e21fb09c22c268c2f2a1e030aca8584c3b6a174c9bc2c2cec67022f189dc2cc6143e1a29850fd885734165a3585863d896163d56091b0ff84a6166d0a09a298c2c2b44430b09a30ec887ec46d0b17eb050d87aac18d60c7b04c382cb42e5a09cd0f718e2163c9a15e69442ce01462f130859cbc8ec62410b1ea30b61856743d72097d0fa285d8c3d061e229182c7cb4620a37790636856a42d860b450f5c4c4163d460983052485fb43b5215bd0f6285d8c19861e229102c7cb43da627e904e9890162d8634f09c02c20043b220b911dd0480163e5a1ea30b058232c68d20d15064082d9411a61ed313f48334c13a60cc3069587d2c2ec60c6d0f4185f8c149217ec9d7cc76443f612af985a98232a65f30ce5063648be63d461753046987d4c19a60aab069585d8c1b0a3f798bc98330c112537798f9687f24105222a095bcc2d4c1aa533798fd9821cc16a61f530f3982dcc4941397985f88bf8252f32cd906404c5e642b21ff51b2c87dfc15fe08a70b6b8243c103e0c5f05df85d3c2cde307906ae85b746d31307991dc8577c7a82338119dc8d5043d56091b164c4cee669321fb091dcc200417a209a3156087ec419e235410f5585aac14d6091b054d8596c1af615fb0543835843fe21f6b0fa688304105a1fcd05d587b8c3c7e15eb049a87b4413c21f8105a08ad642e322f59161c8218410660c3305a987d4c2ba617530659832043e620c4904328288411420d40961ccaf641902086505108b3642b921dc1042c825943cfa2d811ae085f5257b30bd10f968354c2ea608d30f6982d4c3ea60cd304e987bcc3d160ab30fa58f1043e620c6d05028260c14921fd8966cc2f4418922b19051082284135220d98f988fd6645921fb297acc22b42c061e03047e8bd8256b308ad12ac8580c2bfa0a5d062e877024ab308ad1978877042fca3af090accb9646cb2090e972ccae646cb31f0d192c8e9663f6215cd1e544c966134617eb050d87aac18d60aeb0f75831ec130e1ed1059685cb4139a09111dccc79343dc52b998fbf82bfc114e16d7040f8317c177e174f0b3789c641aba16dd13648da662bbe34990fd88d5043d56091b06bd8b266150e2a189a4cc20042fd6081b0f5582eac1a761dab178cc26546e3315e50fc049c664a323b19956087ec256330c49043282884135226a906a04d4663ea61dd2928cc33c457d226c90aef8d5043d56091b06bd82a1c67022a1984568268c1ac21ff10fb5820b441820bab0f718780c16761fbd04ca8279415d927e986a98ff246cd12be996a08b7a267d308ad1e78884a43fc92de9848d82a1c3fe21f2d0f518268c105a1fcd0f71878fc13c609351cb485b0c198617630f15834ac16560b5306698274c3de6160b046982d2c2d6634690640831b46a020c4904c1828142fc21fd89cb4ce1a468d2366910b4c32047cd308650510832526cd31ea306a98234c16a60cd30415834ac4f512c698bc985d8a68d31fc11234c5d94112938698f518582c1a160b530b69878ac145627a98bb18eea62f260b2295d4c24d41aca35891a64822525b530bab0bbd4d6a62c061e031cd4c31f410fa1ee310d4c5df415d93ea984be831b25d533d4119c04daa63d560c7a9354ce1243ba53aa985968aaa667120c7a9954c7934598122a98ee68f2a61ac21ff105b587aac123538a9845987cc2515309a310608b3041ac21e030b09823ac77c2172c9594c29ec2cf61e7b0ad582eac3f561e3b059d8201c54c215949094c31742c053e298bc98d4c25c5309a305fc85fe4193e0ce7042787de47853) (ReplayFast.packedGroup 6 0x1dd304f9829cc1a1638c30b178e70c5d862bc3064082d044986283d0636822746eba09af0b7e8b00c3c7e316d0aef4af0e3e5a0c4917de822843fb20c6d0af68350273871e350f9a82ad43c7e35650aef4bb0e3e5a32c31741832045f7a0c6c9961c7cb4168224c314a18950c18d924c392b88200271871e590bc4876a2618708010f968ddb478ba27bd0b1789c0c41063c4305a08950c18da257114a14950e14921fc904d44a50e100208ad044e82bb410fa3389040082fec140629011da887a1a78871f2d04568ba0c18da089d17de8320411a60cd305598d40419e21fb10bf58206c14361eab05d5831ac17f6177b04c382bb45202087d05014ba0e14921da90f6282314130617230415830ac16a61f5306a9827cc19020be10fec4820e3e5a330306368b80c5079270385e882d2c617a2dbc9981c22746eba2fbd04d785bf43c7e33fd05a08f80c707a15de9f01cb00c5c070d7b0bbd87aac17560b6b040d87ec42c120d609601c2004115a0aed19c0821f43f0216ab0ed587aac17560bfb0f438a4043c0533fd96ee832042bbe08d3066982acc6a020cf10fd885fac10360a1b0f5582eac18d60bfb0bbd8261c67022e3c967ec7cb4115a087104848ddb42c5e1ea11e2e88174573a363d0aef8ce04657a2dbd13de8a0f418da089d0576821f45f7a0c8106a98234c16a60cd30699820ac1566350106048234440fa0b931fde826a43d3a0b22903ec83043c053fbd8eec85c8a5f7b0c490414826a24f7b1fb305398ccb416a616d305f08fab25b7b094b05a587d2c16a60cd304e9834cc15661ed31a808320418120be104684caf617a21f2d06008ccb4507a2f3d063682d2c617b291d06698302465912f3d8456822741852375d0576826a4135e087d05c4891b410b60c5b0f55856ac150e17fb171eca4047759363d9dee83004665a283d1e76856a42cb209af0b7e878fc707b093514ce4a0f6115a16ed052482bb43b5208fd0b2c826ba77bb08ad1d2e8b77415da16ed1dae4b77669ba0b5306a9822cc1902350105f08b6b4181209350468878fc2e6616fd0b69826bc14e6375c9a6ec7ecc2c16375d04d785bf43c7e093517aec2d941129375d8b2c85f242b513b5d8f96887b418da093504a587d2c3c7e0b5304e985bf43f661ed304d7832042cb20c490ed44e976113a1f7d10f6824d43c7d3c5d8f1a87cd4156a1e3f0aef8a6745b5a3d9c902ecde745202339d05434de76573a3e9d1d4e8580a573b0d7b19cec7aac16d609609ecec87b419020b6506a9897041129299d9a348582c7ada0d0a9f4ecce042bbe229d05018ea76180e0c6b067582582453b1f2d0456826f43fda0aed044e85e744fda0c0119968a8742d8a1ec5148e831b413060a490fd285c8c2fda0c2b0fa98332a523b094b05a582d4c19a60d33055987d4416223500950ec7cb442da15a905248230418da094b05a582d4c19a60d33055987d441812350093f6c87b4126a3ded0f1f4cfb618920a4911504f7b62f2a096105b587aac2e7608bb05ca830d243db1f2d16d6832041aa61ed305a98274c2c161f4b16324f3b63e5a0c2905e4831b4135e094b0b7e82d4c3c7e160b18b64ddb63cb217891c36876a43f660a731eb6c2d4c2da608b30b998c4b272db0c050bc4857a262db09351a34485b63b521f2d0fd9821cc16a61f5304a58332c18da09830fd285fb268db0b410fc0491b63e0a0b189c36c79642f122cac9836c22b43c060869048e827226f5b17c1061083202775b09a317ac82bf43dc523ad9a30822b27b5b08f91ab84b6b617c20865064a8582c1a160b530b698fab6116617331a8089ab6181208d09d56c354c440a0b530fd28582c19292cad8ed487ecc14e60b530b698354c1166173306408d40417c20c091596c5c4416a1332d8fd9829cc16a616d306a9822cc2e660c811896cd404425b0b111f16c30243ea12e2d84d189d842d460aa311168c8b62b861ee29116c22b42f061dc305764d0b63fa6088b0b5087d52505b08ad0b018280c3b261fed05e182bb24f9b35410f5585aac7b9a0a11055f4f73610021f8106b087dac175615eb05c887b42439b1f2d066187ae43c4608291a084eb363d4609a30402832143e0a1ee30b1782c4c3cb217890ed487ecc10e60b530fa9878ac2c660b7304f985d8c3d060bbd0fec857a414821fe094a6c330c2ec5314d8f9687a8c1aa6094b0f158320418da176306248260c3f2616050bf687f8c15960cd304554c1363e5a160b0f058342c16160b530fa985b4c13a6094b0f158332c145616731882831b2531b0d79067c8e192431b3c7504d14fa365d9224551d0682f141af227449546c2ce443ea2a0d1c46829bc12de17af167a4e236134617950bbc8d914165a172d0bc688434156208e31f7a87f6c107615ab05d5821ec2bd6174d0b0887742421b3a0d1b2285cb46c1b17711b488ccc2741b2ac1137a4a836100209a3067082b842dc215b10ed882f5c132e177904e887bac13d615eb0f55856ac17560a87066d859ec165a172d14ea8268c12260c130b1c487d63db22af49f7ac268c17f217f9045249bd65d923d890fd84abd613460823147a82e347e292cf59764891546c8a2bd505964a3d64aea337517ba8247c5c512f75922a8d914165a2ec904678af5266eb080106708325c3ef239310ee8495d6100209a306548f7544b6a3fb5067082b842b621e5705eb8baa43da23c758f75857ac3d560bab0543859ec3ff63a2105964fed66faa080104d182fe42ff2091f0f778e194634a08a519c485f6a4b6b09a3040a8ead417f217f90bcb8e194114a2081061d4ead67faa37d50400822b413460ce10f7082f5c646a1e4d1c9a87aac150e1ee304e682cb414f61e7b0ad587eac3c7609bb0b038201c5c6939358456858ec3d760bfb05038b8d64c6a3e55063a498d6115a17951e3085992646b08ad0bca85cb414f615ab0f1d826ec10ea1fb5101ac34742cc93fd58bab8df525fab26550f514df565fc220c11b908af5676320bf10bf88c5e27bab0cb105588d9142e5a1f7118ea4a756139a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc90ad48ac64517731930fd94c2ee2fd6091b1e8d4fcee115a2b9b18ed8e0ec3d560b9b1e1d8316c2b56176b0bfd82d8418061f350f3e82bf42efa1e3f04d782bb42cb21dc90b768e5cc2b513c3b868c835a415fa256306014e0ee115a0b6b042d82fec16c20b19060187cd417121e7d057e85df43c7e09af0576859642dda39730ed44c76e115a2edb10ad85aaa5db708ad04d18d56c173a0a93057682874183a081d058c8216c18b60a5b0f55856ac175617eb048d827ac2b762d5b050887b4415ea0c7496adcc3ac3f61355b84568996c70ca17fd1f2d8856e3d5631629f2dc5fac2f0e3b130fd84996e4f9a17fd18d187aac1736165b1eb1822b41a320b1906b48287415da1f9d042c4be6e1aa617d3064085d9476c12b9b94d1835ea67370abf0ae18846c3d561f1b042d82fec160e2d1b05bd85dec11f615ab05d5831ac1a36081b0bcd821ac7a360d19058c835a415fa0c030bee87b227e370cd304694bc6e3ffe0d530b458772c19020b7d0bb285f527a373c1b04004b46e115a276106018328c2efa0c4305764846e100216ab0bf58246c17360d7b0bc389d8450363c1b8f5087ec43f02082d0bc887fc2503737eb05d58296c3ff63ceb068c4dfae115a0c9b0f838328c18860aed0bbe8300c3b2617fb0416856ac3f620c5b0f64891b25dd73c6b147587a8469d53aeb852d820ec1a3238eb04524f3ae18060afd06b44d3ae2c1a332b05db4e3ae2c8a0d689475cbdac7c2530eb8ff8883ae10023f6b8bc887e025ed7336b0f5585fac1236236a95b5cb5ac1159336b8f758e5aa46d71fb10f22895aa5ad7087d1ca4885aa4ad71d911ef14e5ae700a15d094b5c2eac10363af890b5c7cb45626326b04d785964414633ed0ed44c9ae2e322e529135cf92c10013c6b932585834176e0abf10558daac7f561eab17e54feae134617eb05cd82a1c3f621ee30ec88221418fa15d104f5857ac2b560bab044d8316c1076288b04524daae13461ea10f82828443ba21eeb04f587aac2b560a870f0d823c4169a1ee29055c22b414da16ed043e8d4ac3d42332a9595c7bac3ba1332b90248598246570c5b0ad5827ac3ba1352b84568268c73960a1d17e587aac2fd60b9b054387ec43dc61d9104428574413d615eb0ad582eac18b6083b0f0c82294148a0d6897e5c268c3dd617db11e58221445a533cb9c588261a479708a51ee5c57443be20b91105887ec2739730cb0f5582dac3dd60cfb05fd8361c18061e030f3e878d43e6a1e3f1ab9857f43bf615ab0ff58934a619709a30bf5857ec150e1fb10f718b28c3b2208850f9a857442bd60bab041d87fec114a20a106014852e12221dd09f25c26443f012e4b85d587dac2cc1264b855f8b62c3e0a284b05438fc2c3d5617dd062182c1c2d45284b84d187b8c18fa1f8305a68344c1b0e0b870f55856ac1af6170717164b62e1346200b1f8587b8c110a0c7d0fc18e42c4ec20d7b0bbd87aac17561f1b042d85f6c1036179b045287ec451170a4506b487b243c313f0b845682a1c3d0e1eab05d582c1c2ef6276105768770c1545350b8b2c877242b51390b845685a8c160e1f070f5582eac2fd61dbb06bd820ec3ff61fb105768229418061dc3062e85fc43be20bf49005c22b413460a6d043e85f74188616a3058387c1c3d560bab0afd82a1c3ff61ee30f018300c6de61f350afe4dbce110a17830b5182c1c3e0e1eab05d585fac10762ee29279c7cb4180a1e590bc48e30c67ca33790b39832842caa09d310c982c2c18da0b6516c04d5ce16d231731cb9c7ecc16a63fe498b9c200413463eb30fd88206c14360bab0635876ac130e1ee304f18221414860d1306268fecc40e738950ae84fece3ffe0bc506bc8e1942ffa3fe513a982d4c1352088b04e58dde42f7a08650faa886ce3e4216609f59c7cb43d4609a30522876442ba20c2506bc8e1942ffa3fe505a98574c2c16082b1a1987b8c13c60a4306898a34c18da0d4b05a587d4c19a60aab069585d8c1986179306c28224c3e9a1ff1058d82eac2f760d070fe187b442b6a15f49a19c20043e5a16870f43856ac17560d1b0ed587fc43e9a16610f6887c8413c21f8105a08ab4c6ef20c810ad487b4c45f21ec504e987a0c480a1e229d69c5b0c18d92ad38624821941a8122d38f718261c18d60a1b1269c7ec471a71d910ae84a34e16ca08290b8a826a42f4a0b890f8e49d4e10021f2d05c4831243e3a17a50fc08864c16820c6d064082d941aa625c10b8a4b94e137a33e50b178c94c16123e129929c268c10fa0c7d1ac9835ec16f6177b0f55856ac17560b6b0f2d8206c3d0e1fb10f718291415fa1f990bf4859826b2708ad0576823f47226229298c9cade41901219384a587d2c16a609d30b0587b4c5b021765064048a4e134624930f718a68c150d24938b228a68c115a17eb0b2d85e1c3f6208590f2e8ec4e105a1d929589c7ecc10e60b530fa98252c3c560ccb1b314e44e2fd22e130fd88d04c7c27160d05db4b84e13461feb050d856ac18d61e5b04c387e64582716450f714d04e100209a3052287e643cb60d5b0ad587eac135616870b8d87e043dc60b911ef1c20b43fe12de3979182edc161221a30f9a82ad43c7e2d150aef4bb8e7d221fb09b71c20042d5617eb0fd887e0419e20b411a8083204189208650bf08350261c71f930f4185c8a7ec7081b050d82eac18d6177b04c38d98a66c70d7b05438d98a7ac70c5b16b1c56ac2ed6166092b1c301c18d60ceb0b304c58e3e36085b058c828743d9136638f96822b43d4609a304de821f418fa0aed0f718227416260c6d0bb1829243f4a0d830bf64de8e3e5a0d530f6982d4c13a6160b0fa58b68e192a08950fd28e68e16ca0c6c94d1c7aac63470b6b0b304868e65463ea393e68ba8e1a1a0abe9b51c768412c126a38432832527547098706358286a65472d41165148a8e177a17850bb14b28e2fd60a87137a8a404178a0d791ea24828e2cb227709f91c7d0c2ec52f238f968b3f461860a050ef08282411a20d33059985ccc16a61f530b698354c1296) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d306a98342c501d25af85fa85fd43c1a09b498d7c5d942f8208950b058342c16a616d3045985ccc425a25209e57c2004115a1fff0fd887fac10360a1b0ad582eac18d6166b0f2d82f6c3b56177b04c382bb452020bdd0ece85e742fbe26cf1f6787edc3cf2282f0fc0498be401e27f71517c330c70d1322f8f5183204689e08d31a17c330c19a6382f869585d8a505f0b411fe74c0be3dc609cd0ec94ff3e2f2a0d610b30877043c6a1da10ff4877a4114a17990fc887a8c128a0b1313fb8839c501d3ecf840087e0417221dc09367c20043ffe1ff50b06881cc3f6d3ccf84d1858f43c7a39e105bd85dec3ef608fb0ad582eac3f560c6b0f2d85b6c17b6081b0bcd87a1c3eb6086b14808fbd4749e1fb105c685e342f7e16b506964e93e2d62224f1927c7a842cc1224f84b48e13c2cc12c4f850887742689f27e91c348a03a709f080104d182dc43ce217710fc082724114a0b4114c78280c631e16b50b4987b8c1a261643055f4a63e2ffa0d6098c7c280c3c6a16b50fbf82bfc114e16d704878207c18be0bbf0aef858bc2f323f0f0ffa858343ba20bb69f87c268c461e1ee304a28344c10721f9104dc48c3e13460b130fb1831142db21fb90b1c82a0c128627f71d0782edc1a1a1dd09d07c803c501e0d531d568881416a616150ede8232c2fd9280f86408deb44d45200f844a834546f5a1fa5110249fde62ce1ea29dfbc7a841a312bf7954b87aac16d61eeb1d7b4b7de5dee1fa5046e8260c76ae35771e6b487de17f622d70ffd4bbde3e5a205719088b0da75ef16d1157bc79c42cc132f78f6c8a5dc73c20d7b05bd85dec11f61eab0ad582eac18d60b6b04ed85f6c1a36081b04358229450ae3d1b0b304d5de6f5a17ed157c8354a52ef0c79040085e54646e0bb7179b8965c5b6e08a50bed87f6c10760c3b0f55856ac17561fab0b55835ac2bd6159b047587e0418d21ec10b3085b443ce21da096dbc22b444ae0a690634824745d6e1eab05b58f0da5d6f080104d185aac2fd6091b0fc08a55c3d820c030f4987fc43f620b7104b8859844d2216d0979bc268c546e0cc9043e829a47a2e1e9b0acd822943d560bab0f8285aac2fd6091b0ffd87ec41806226b0f4987fc2546f303704564c8de706e16ed161b4f0de13b62856961bced5c440a37ad1e6b4e0de115a2597181bcab5c114a2dd70bbe82bb41af61eab05b587a6c14d21fe90b304b75e5dae0a690acd82eac3ed61ffb0601828642cc12ed79ecb820643d560bfb06014ab5e2fb6083b116bc7aac572d3cd785e88de8c65ce2dad064085d94112208950fa88582c18120b531c544ed5e3d460d330f9982d4c13a6094b0f15858ac54cd39578b6985cca52af17fb04038301c2b561fab06358576c18760ceb142b8229244af099b0acd856ac175615db0fb58a15e150a0b710b304815e3e96270304e987b4c6f59279799738d402772f15ab0b4d4ae5e1756159b154b831a27b2f081906018aa5c70512597924b829a418d23e970f558aa5a7d2f1f1b04e44ba5e115a1795148b49a5e1ad61f6b198b4aa5e100208ad0b55835ec3f020d2905764925e115a17950f4d8266c2b361eab0ad582eac1af609fb0ffd8e85a662f1795118bc76842cc13d17841d82eac2b360a68928bcaf04107539178b62857a2522f16ab043587aac18d61efb05fd823ec742f167d057685df41805221784a582d2c3e960b5306698274c1ae6160b04b987b4c162a176506408328457cf15e904f4829643cd13de78f6087e025bcf1e590424876a24bcf094b127382d4c1a6531e78b37821e452cd3ee785108da825dcf0bd10b108cb9c75cf1f310b888f8b265cf0a090fa882344112215e106404939e4e060a090ef08234261cf1eb505ba4839e1aa608d30f6982d4c19a609d30415834ac3e962a669eb3c59a415312d678ee88574414223e4b0fd84a59e5bc6166e98b3c582c1a160b530b698252c3c560a2b1533c919c2ec532678f2c876a42b5208490fc48dde248cf1f2d0fc982c8c2e4616c310704fe9e115a17950b9d822ec1af60b950fea88e9e3bca0aec9ed3c5a842ea92da78bd085a445f3525a78400822b43e6a0bfd0f1f89c9c135e31a30f558596c1af60aed179387e02794f0d53046987b4c16a60cd304e98232c1a561f4b19b14bc9e165208589b93cd1b4100127278b2c877243d0a15a90fd982d4c11661e7304798d4042cd21fa1064c4849e7f8e2fc705df8b78c64d609af0b2c877242b521fb3043982d4c3ea6094b0f158332c534633629fe3c207c5f8f16b51b638ed1c115a0d7b0bc38b30415da0b2d0bbe879ec3b261fab05ce8201c2c053ec79bd1832025d8f0bab040d4db1e418e09a29363c200413461f210f5082864183217e90fc082d044a8e16b513a38831e3c8a15930fd88f8541659274791a38ed1e3d560c7b04e682cb2468f17eb166087ec46a8f39791a8a4951e103e0bbf1103859bc3e5a08ad059c8da1c178a16450f22826bc3f6216590ee485fac103615a90f5582eac3f660873046d85d6c2ef60b530fa985b6415da0d5304a58332c1472089d0640831b4150608650b2485fb26d0f1675185d87aac2fb608a50bbc82edc2c1a370704d782bf45c261f991e8d8356c3f56171a9b83c59643b921e850ad487ecc2ce60b5304e98354c15e61df3060582c2c19020ad9043282ae4192a1f150b618c81e126a16e49103c7b645bc6326b04d7859643b922cbb0ad487ecc10e60b530fa98354c1166094b0f158332c19023f630bf087ec419e2350094fdc76ac10d60bab063587a1c11f62b6a937dcce6c2c1a0bb7055f835e47e761f210f508edec13561dab0ad582eac1a36081b12b587ec24ef71d910ff84edee100208ad0fc082d04172230bb0f5587bac15f60bfb0f6882784597609af057e8300c50f616ed069e87e742fca08590ee08256c17561e6a943dc7cb4577608291bbc831b455a627bb84a582d4c2ba52bbb8f9687a8c56320c8106a98234c3da60b5306698274c3f66082b069587d2c2b521763063687b143d0616c30f114b2ee2cb2) (ReplayFast.packedGroup 6 0x885198b50b863c7a476128709b386b6c27840a670c7a8c2e46082b061582d4c3ea61e2b0f9587f8c2ec570e18fc989f22a1c31e350b5a87cd411fe08a70b6b8317c2bbe1e3f2bd09f5828ec317bf0b5a91d02b6c308ad04d182af411fe16b504a98f50442fd7d6184008e7841af60b7b0bbd87dec11f61eab0ad582eac3f560c6b05b587a6c10b608db0bed82f6c1036179b0f4387d6c10d617a914808fbd43f623d410b5a87ff43efe0aff040f82efc2cc246a105b8879c42c5e08a50fc08ca04e4421ec10b6c8251457ee0c390fdc82c4c176e166f04a48b0daaf431eb104d8822c485421f7f047f82bfc2dae081f062f82efc74fe0d7b0bbd823ec3d560bab0635825ac16d61e9b042d85e6c3d0e086b0bd48a404c5427aa10f1f5ba86134617950f09859f2ad431ffd201059a86148a1f98a350d2a8410017aa18400835843ffa6020a550d9f043f02162906b458a863e6a0d60a150c5ad412a623453c205b28648221f550bb28c64c111564a18f96831b42e92094b05a9876ca91431fff37908229c2d4e15a71cf085ad47a816f21845687ffcd28208152c60878d4bd820d7b05bd85dec3ef608fb0f55856ac17561fab0635825ac16d61eeb0f4d8216c11b617db057d82f6c1036179b0f4387d6c10d617a9148087e747dea62210bdf85ad43cfd7a2184d1822943fe2088514605c886df820800a910c5d34125962218411824f42d6a1f350ffe87dfc11fe0aff0b6b8243c103e0c5f05df878fcc78208b1201058086bf821660a010c598410025fc1a7e09bf062c521f80a7e0c5e541ad21da133e0c268c3c320d050442877142cde1ee305898cbdac78308010fd8821c42cc21e7105b887e04650208a50f60858a42db216d104a2830e43f720bb705898b7dc2cdd5ec1845687ffc74fe16b505ff85f5c191e0d1f05af859fc3dfe09ff0576822742f3a1f9d0bd487a6c3d5616ab053591302c9831f0d0ae851306100248810fc056306c18248c0b460c244cce8148c19ea08e9fae18337ad12348a03ac18308ad04d187ffc7a825341055e827fc12a6217eb3a0c78342e9947418fff879fc78fe095306bd8daa4ec8153418456995048e0143419bd682252fa83168b0b2587b2c2faa159d056182b32ca8308ad0fce9e5062f52594190308566ad28352413520919047a824140b0a0c5a0c2e454141845687ffc15da39e105ee85f7aec8309a305c685e341a5946418fff827fc3c7a0bdeb520c7ffc2d6a0cb50bef549063ffe0cff0f1e8577af88308ad04d182e2417527801055e9e6043ffa78419ea08e782b0830d730415857a4158a0b22a820c2f443d46098d0ec687d5c2b6e0b5504459f6041915678185e887a8c3df21df90acb8573c3e6e09e906b982dccfb030b530fa98354c3c16280ebac0c57c43e61558184458212c8b03164d0faa5e606100208ad0fff85e5417fe15a70beb8323c1a3e0b1f05af859fc3cfe1eff067f942042fbe7d010f5585aac14d6173b045d835ec172a0aed044e876742f3a247f059f824d43f0248810ffa9ec0291030b411fbf87702a10308ad0bca832d417ba0aed06bd87aac16d61efb3a8082d828e033d4105765ec06115a1fff3e8087aac1af60aed05ee954042fbd7d018bca82dac3df616613a80c306414f955018fff858343f6e3b710b9a9f004d4021fb10ec8857443dd61deb0f5587eac2d560a6b049d835ec3b363ecf1ca88f3c2d40317eb040d87aac175662018f75876ac4d9d7c018bca8f07c409209eb0b30856ac183209fb053e5e006100208ad0fff85e5460fe1eab0b55829ac2e7608bb06bd82a1c52023c7f1d3f87e041682217f05ff8569c2fae0c8f068f82d7c2cfe1eff04ff82bb4172a089d05ee876742f3a17df123f87704167e09351fbf858346efd3f7f8fff89dfc6eff0b910fdb49dfe3e5a1e7915d78a1bc18da1fa512338d5fe689e322f0661830844fee0c9490bfc22b4134639e10b5a85af450fd3a7f8fff823fc73c20cfe913fc786c11e13c7f8fff829fc73c21e7e923fc5cd41869387f8ae682cb250ff20c105014c1fe3ffe096b05b582bac3dd61f1b0f4d8236c2fb6163b0f5d831ec15f60bfb05038361c4d7e09ff047f8254c2d6a3720935fc200413461fff158f87ac4136208b11eef8b77c3efe0cff057f8229c2dae090f040f8317c177e166f0f1e8e7842bbe0b7b0bbd823ec18f215ab05d5831ac2cd61e8704358a40447be1e450ef887b8c1ac209e30f1a87e0416821dc104b28df7c176e160d1def4df7e2ba22a890b684ef7e689e200f066189fda47bf371f04524f77e1192331696efcd97c7dbe271f05b085ad463bf1fff0f06826fa7dbf08ad15af8e37c3d0e0bab0bbd82bb42f3a24df0452858b41ac124df8ef88a67a71bf09a31480822943c8a1ee306b0828b41a261e0d05a14ad7e115a09a30f2987774114608a50576879142ef60d6105d5828b43d0e2dee9b2fc22b413461fff1b8f8ea7c114a1e450ef885fc41ac2092d0b5a832d4573e1ddd057685dec17561e8712cf4ae7e115a09a30fff824f42f3a299f12cfc7b8c733f1e4d04df4a67e100216870f43856ac1756166b0ed589022753f0801148085a1c3d0e15ab05d5859ac3b56177b0fc0883ac72a1209f8b438fc7e2b560d1b0ff84dc7e2cc2271f8bca87fa43b412b1f8fff8f33c17fe15a70beb8323c1a3e0b1f05af859fc3cfe1eff067f8f2bc10e2281f0bef8f7bc3fea3c1f8fff858343f6e2c4f04df4e07e18221dd0940fc22b4196a0bdd05b082bb42ee2177b05d587a1c52020b0d0b964f7be102a35ee96f7c344c3dc535ef84568208c127a089d0ece85e743f721fff197787edc3e1a2aef957b8774265df17950b328d3bc3c6a0d609a77c20043ffe17951cb782d04635e1f81059f826ac3b5617350ad582eac19761f3b05ca87b343fa9256f8b218344a72df1f2d15d78a1bc18da1fa50b3087ffc3ce21ea10bb8834bc137e246f05418783414e9246f8b9187e4c4f5d286f84a587d2c16a609d30b0587b4c501d27af8f518934458a92baf8415828ac16a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee31ccf824b2d39351c9061e87ee4c39151c9be2093f82c39309a3376487b8c13c66448b764c7ffc150e16870f4387aac2b560bab0f7587a6c2d360bbb048385aec2ba21fb73a489d324f88273e0ba64c2004115a0a6d050e87f0c2f5225af2464c5704115170c98fff965243f6e56710667879e49e916f499f8f826aa9e9357490f559c222ae931ea304b582dac2fb61661045289c7c10465ae10b7688814a71215a313fb9c3029a9325850f755d5263ffe17c51c48959c43f6e5949b8a487aac3dd638d2b8a4c246c4ef551498fff9ec24f49217c51c48959c43f6e76499c6987bac2b9a1d9112c25e9262b9a09a30fff9b6243ec609e3322495124175615eb1c6987edc3cf25490aa24de1c413456449845687ffc3be208450fdc9a144a7121fb70ae887bac2bd61eab05d582aec3b761e070b3d824b43c9a09b504fa857d42cba1fc2a9c4c98bc2eca280f14378aebcc8616d8984568268c3ffe42890ef8879143dc60a870b4387a1c3d5615ab05d5825ac16d61eeb0f4d82eec2d76177b1c6987edcace20ccf0534831a4eba233173144c332415d942898fff9c2243d56096b05b587bac3d3617db04528e34c3f6e56712bf88333ae11316ab048d8c3aac1131f2d06b28944443c22ba90fd29dc263da627e904e982b0c69e17b0984d187ffc2f2a40f10fdb959c471220ccf3f789a0243c8a5c090f7199824160e17070f838221c3d5615ab05d587eac1ad61f6b0ecd8598414d20c69154b833243b41660984d182a8c2d460c130496831ec2cf61eab05d5835ec2b3669b0ae04c2a1c3d0e1eab05d587a6c160e177b05519a6c42d456809b3f885c1c3e0e08870ad582eac3f560d6b0fb5820ec3b3641f0abf8cdc7c14d167f184568268c2f2a0aa30b519fdc493e21eab06bd82a1cd3621ee304cd8566c138615ab05d582bb410f6167b06219488293e3096b05b587a6c2fb641f191ef829a2fde30bcd05f885fc4d5e20aa30b519e3c4bb622cc116249a6c2d5e31795058385c1c3e0e1eab0ad582eac12360a8706b587dac107616613d1087682f1e309a3055185a8cbb620a1334d88945c114940f18ae691dc2fee309a306098284c125a08a504bd831ac14754771af388268c154616a332b88304c10861f830496829ec2cf615ab05d585bac2bd6214ab2b8c268cd2e21eab05438c8b2d2e317950f7587eec18f61dd13b38824b2fce309533258579c6190e0c6b05f58e34aece30bb50ba6559c617a21621053c8de8cb4a2160b0f058342c16160b530fa985b4c13a608b305d98322c2e6616733f5887cc2f0e3083b0b3d822941226092cb838c2004115a0a6d048e87e04180616290f60857f43c8a1ff0b3d8c2004115a09a305e685fc4598208a50f098300c14ba6fc10afe576c613460d7b0bbd87aac175617db0f438229414261ee2b4d8c22b414d20c690f2e82c7415d941b18bdc8cb9afd630a090fa8823442bc21de10538831c4190208c1215856ac63e5a20a31bae8596481a20c80b158c3244190142b18f96856a413521e590fa487e9413da1f54b258c2f443d467a3104c6856343b1a1de70b5a83364dc6215b70f3c938c42c161e0b068582c2c16a61f530b698274c1aa6168b064585ccc2ce637ad06b08c5c41a9e713106408219412aa16410520876a4926316c504685c4c62eca15d53098c7d042e8215a92f18c5b143ea16e319db88f6229c63765123288de8c2c422eb106a75e8c63f7256d121188599ce4637c313b28907448ca14231bc189f0c62c160d0b05a985b4c12960a2b3218c9fdc48ce2a2ebc18c2004115a71d11c488359c2b9a1d91326087bac3bd61eab0fd585aac15761dbb06bd857ec3b3639e10634829a4eba20aed048e87e04da2216290ae09f842eba308ad04ae879744b5d45d18ae687c343b2215d11e1882cb2e3a334691f3498746190241d186a987b4c16a609d3041587d2c9ca156d18b5a833645d623d892ea891d44f9a234691f3490844fca20c80be68c7cb42c160b0b05a98274c1aa6094b0b39857347dce5f510b9b859646eba24f12068c76a42c920c6cafa8c268c2f2a0a4506b085dacb02208eaa3a8c58846f465a5135a8c582c1a160b530b6998d461166173317735f5463cb21f48aea8c2f441a6e51510b058342c16a616d306a9822cc2e6637ad197387cc2a2a37651210891944fca30d5305a9820ac9ca3246734285d94610ca0c21064a599463d061748a328cdeb448d20c80ad28cd1a4501d6a518b5a8f9c45d620d36a928cb50448496251845685ad41ac20b6b067587aac18d615fb06038780c14061d9d0afe5a1463d4608d31a1789fa2a0a31f2d0f51856f43bc61f930b91820ac14560b530b698354c12960d0b1f738bd7418d973918f9687a8c3ffe49910b058782c1a160b530fa985b4c3c5615cb051585d8cb52217bca4c8d86442eca17c1044a586463e5a1ea315d78a03c11a637a30669830841a5667110bb196a463dda3454b548c7bac3bd61eab0fd5835ec3b3639e10534831a499230cc9154b5d246b122549193179fc442eca1fa51abf562463d4615a30ade89fdc440a200f0bb28a03afe2343110f9657c462c160b5304a5878ac7e460c6cb388c7cb43d460c8114378d13c11a60c6d066987d0c705d4311931782d942eca4be0b688c7bac2bd61eab05d5835ec3ff639e10601564463c1a15e6b488c56ac3cb54911ad0882002e22308ad04d18324c10ba15fcbf08c22b4ec2215fd042e896baec235fe104d15584610021f8104548ee5c13555a118ae68fdac3fe14a11860087e24501e3cc90ed45084612961f4b05a98274c2c161ed306408d1a42eca4341069b560462b561fab043d830ec3cf660118452834b4d1820b2caff0c324c4b5d6fe185c185c8a9fc31fff05ff8569c2fae0c8f068f82d7c2cfe79e0a5f0ca1bc18d973e18f9687ffc91420c89217082ffc2b4e17d7068f82d7c2cfe1eff3cf0c27fc19fe53410f1a832d4d4820823045696b843d5616ab0535835ec15da089d0bce87e7489815ae1845687a6c15f617a90fce824f2c5c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2ea1fcc2f443d461fff243c85f3c12ee16c73e7c597e611627468a2fcc2cb42e5a09cd04d1825343c9a647930fccea8c3dc541f9bb148c99afdf31f2d049a8de8c85f2160b058582d4c13a6094b0b399abe65bce15a90ed4831b43f122f20a17ccc5b442d17cf98b1782d9c1a5e172f0fe7824d46f4675792c2c96944c6725b390be8830243c160d0b058587d4c2da609d306458312c2e6616730fa88234416220c8104328790414821da90faa87b142c9a4d7985f185c8aeaf35479059b555e667ca1dbd1279515e619e208b12c9c565e63e5a0c810432832843f121da90fd9821cc14e6167305a987d4c2da609d306058774c14560b0b06a096c642bc20be10b72941e42d3a3510b63cdbae43e62747985048b742a8f31f0d1546591e62c7e15ef0fd85e1e66e4208ad0bca8ea8290f364b919335c1e68b720b36a83cc2f44ed72789938dc87cc418121f5105888320410ca0ca10fc4876a43f66087317ea82d4c3ea6170b06458312c3f961d950b2682e0c3b7a1754a2dcdf5643f9d79b98501876743c0569b985598fc6ce37308b3055982d4c19a61fb305a596ac2dd730c090f8887d42ed730d330b9982d4c2da60d5304a5829ccb5614ab98bca82dac3df60bfb04b08280c3d42167cb65cc22b4134617951f30552e66a1664b98f5187ecc14e60b530b698252c3c560a2b1233902e62ec60cc31dd457ce61af20cf90bbc87de470c957398fa982ccace731d950baa51ce6ee121f2cbd9cc252c18d95b398f51934e4e7221f930ef185c8ac6730a2b15d785b4c18020d0b2328534e63e5a1ea30ede82ef493225f111c34564e63ffe7e3904ff8205c12a616b5066c88d12fc737a990edc878941a4a0bc5376c878d483b255d93eac87ffcf87271d90fbc87edc2d6a1666be1cc7a8c3ffe4fd90b5a87edc2ef20d6f1fb2828847dce1fc134288bc042b461f930f41941442c0a0a4d267053f663d4616670bbc87d9c7eca0a211f738354cd0a2220505a98568c3f261e832828858143f4a20052670557663ffe59d9060b82cd413cd59d98fff85ad42e6a0b3eb8ecc7ffc1ace16b50667507663ffe167f0b5a8779addb315cd05e887a8c3ffe68592dac856343b1a167f04318779c147e09353d2c8353c99b24f990adb533663ffe16211bd1969442c160d0b058582d4c2da609d3041985a2c12961dcb0b99859ccb562713104308575417aa0b6505be56d66c2b245590fff93564fab209e73d2c82cfafab3093539185756616a616833870535661ace3ca91cbc995663c1a094ea2acc2004b0b209e706b08f2a416d6179119c4585669cb20ca927cc9be646c8a5a58a72cc7ffcc8b21f790fdb8599cf4b35259252c56966165a6a598f06826da94b37da90f068d51aa4b30d6105b5833ac3d560c6b06bd82a1c180e39e13c2c591669f320d36a22cd06c43e6178599dd68580ab0b309352b385a1663ffe4d290ef38305cc3320ca93bcc9be62bf33254904595be662cce4f998bbc8a632ef336e290bb385bf410464399374c56e663e663b5704e985e4c1986162b059150e662f2a0c7b0b3d879ec3d560bab0fd585cec117616fb040382e54526149998ed987ecc3e9209a8b0ccc7ffc182e0d67334c9ba66b2220b2ca74cc95241645769986a08d46416656699863d9afa43cf57a998fff9b0a4e8d21de7060b8279c12a61dcd059a9d2648ba21e790b335d2668e32389106ac95c642ecd78998f968354c3da60b5304e987ecc3e96375d3f8ccb79c18d95f198f968354c129632f9064055c668ba26e290b3351c66e63245d10b3356c667dce0c81043287c52e63308010bca95064148a1e45042285d9cdc520d672b0c87aac1536173b045d835ec172a0a351cf08a524106a1f7d0ffd82eac2b3648c90634558661002179505fd8a52416f6177b047d856ac17560c6b065d87cec10d66c1985ca93066106a0be50fc055066ddd267e906b385884a4d21eab0bed87bec17f608a506829bfa42dfa6c68b7f4c22b42c060a030ff69ba82cfd343e9045285f6c18766be98f5587eac1af60a870403880a287d3170506829a7a43d561efb05fd935a419fa16030501820f4dd4169e984d185e542e7608bb054382e543dc60cfd051a5bba61346566906b3923a43d560d7b05438e784499217fb0ffd8201c2b560bab0fd58576c2b360c3b0f3d831a414d208a506968244c99220a84a474c200413461e9b04ed85f6c18f60bfb0452834b412260a8530b4935a419fa16030501915a473c2081905bd85ea42b5615c1065d858d29ad309a30f718a524cad32da90f43515a62c060a030aee820f4103217a9194095842c2d316fd0b018280c73c20be905bd9a444cd41566984d185e542c4252690f5585f6c3f760c7b3008549a62f2a173b045d82e5498d26c69a71485d9a98d316fd051a5d1a6b4524aa904a985ad419b26e310ae6966a43d6e0a3f3fd48bac43c9d7fa98b1090ea4f7520a452714832baaf530b530fc987a0c4f917ba9a5d487aacd7530c7b31d452ea612361ff10f068e5e2c7531e0d059650ea6bea27da984d18358411d63e890fd587d8c3cf662510b09834b2b35308011ea0835849a520b6b06758c5c43be21eab063585aac14d6091b054d857ec150e0c071af88932295531fff0b3f82cfc2e6a1dcd3654972a62e4a30b0b654c22b42f2a4f291c48835849a520b6b0522879143d56173b045d857ec172a0a35041a8317413f94f298fff85e54a2524d2905ac825643b5e43290f55825ac16d61da10f3050ca63ffe091b13bd9b8a43f6d4d298bca8358445520b6b1cbc87aac2e7608bb05ca87dd4106951298fff85f14148a62290ed79b8a62c424e299a859d8a63f660a733314c2d4c2da60d5331a8568a62cf21e791c48988a412a66a50b114c7ffc167e1fb70b9a8b942d8531fff046a824d4fce2167f060b97f24104a29010b4387a1c2b560bab068d876ac92215fc998ef93f22df931f0d0fdb53f26a29215cd04d187ffcea9270c90522877c43c8a084534e48333cace21fb70ae887bac2bd61eab05d582a1c2cf6) (ReplayFast.packedGroup 6 0x1f31050498f92d26b1ea30604857142bc62c68b09ac2f44dc6a645505508eb9adc6b1ea305de85d8c17063454b31ac5c443ea1463585e887cb4ab2a5bd5064485a2411ee0c0f0680876b43b521fb30439829cc2ce60b530fa985b4c13a608b3060582dcc2e660b0b23ea87cc4dd7216e5044a87c5410aa0c550b7451f5615421e05067456f5617a21f2d0f5191154b3aa71d5065087e243b5208730fa982dcc2dd20ce90b9e87be4e34959d58f5182d8c3f7e71a4b8eac2f443d4650d50f7c8287c10620a3134229361499aa1f150fd28215418aa42553e3282d4c2b520d5304598252c19020c2910a053356c9aa15a916f39c152c9ab1fb3043982d4c3ea65f1905b9876f4778150d58f9687a8ce34a173d055682e8c96aa70550ad487ecc16a60d5304599ba5419014b55a12a82d4c1aa608b3064093954166617330f9987d4c2da609d305b987f2c14e60d0b0b158e30c112a1f15062a87ba417060ac50b915395617a2212d0f9882a843c0a0a090f7487d4416e608c10fa9821cc2b5142558519834cc1ae6160b044a87c5418aa6455b50a87ba288ab0bd10f9687a8c3bf20cbd38d25c15617a21f2d0f518267415826b850640831b454820d530ba98234c2e7a0cbd05a987d4c19a60d3306b98282c156616e5375c87cc415425b84aacac7cb43d461fad068182c0cd52a619505a9820ac1a45619586a983204e52a1fc90ad45ba5617a20cc10560856a414e616d30b99884b496296a958fc4876a4e52b2211053954a563e5a1ea3218a85eb43f5a0d0305818598c3cc608370b9f824d4a12a3e6925088ade42c15509585e894c54112a160b068582c2c16a616d304e98354c116617330b3993e1419014b158f98828243ea153158bb298c56575e0d22a18ac7cb4e6ca5415310a87ecc10e60a730b3982d4c3ea616d304e98354c2c660b730b9982c2ca42a0935217c832547cd20c890b449a85415d2165506745a856198a0c050f0297692a42b0bf72472588563e5a15a90ed48e30c5bce0a890fc49d792a82b0bd10f9682a942d4a1ea50fb782e7c3d3e1f15049a8582c3c160d0b05a987d4c2da608b30b458322c2e6643e50f9882a841412095531f2c29c411a143e585e8830243ea216f104f885752ebcb1f2d0f5192394126a7ef9210885cf43e7a08bd065e8258c174674e50560832041aa608d305a98334c14660d3306b98582c10960ab3064a973941542478512a057396c1ca1ee90f0285932e9cb08950b0582d4c1aa6168b064087d043ba948e584f7824fc147e4c04b072c7cb43d46099d056083204d70a0d53063682d4c2e7a08bd049f8222c126a0b54b9b2c2f443e5a17010f8087d8411c209d704ab85d44126a0d330b9982d4c2da6094b05398342c2b522de7044a8267418d95e6585e887ffce34a0921059082cc4108e0b4704138569c14021fd124d2858848b4a6864be32c21cc14e61f530b69858cc16e617330f7483314180a5da4b432dee9412960b4b05a98334c14660d330fd9820ac1a5615a91c619e89411727da4bdd2c7cb418da73a50b619b692e74b0a2b0b69829cc105215a8bed2c20442ea15da5840882342db4b7a250591878ac3f260b533162516963b7a084916f38bd242dd149a5aa3c8791ae34b1f2d30c29a114e84a43c506008219414420ca10fc487c543b521fb30439829cc16a61f530b69822cc11e60c0b0b85878ac19561dd306458312c19961fcb0b99828ac1a827f2537129d8943e1a15b6bf92c2f443e5a1ea30af082f84c64a098d0ec685e8c2eaa1dbd063682e0c2d3a0d22b192c2f443e5a1ea30eca9a8943e6216e5060482674153a169d0fa885bc413e21ef104cc8cde4158a09052f12c224c2ec56e258f969cf14ec4b1d953512998962dca46258b4e9e8963d463e2905915a89617a21f2d0f5187d9418da1dbd0bf685d5414e24c2585f185932e84b094b05a59ae1416a60cd30fe087ecc1ae617cb0415825cc71862de70ad48828c15821e690f8a8225410aa0c550f7482b14120a6fe0b9e2c7ffc2c1e1f9f284250f1610021ea30fff9831419ae160f0fcf859fc2f461de7051f951e42b6e1621296298b1416a60d53064082d043d9a3aa8bb62c7b34165a0c7b0f3d87aac3f560d7b05438201cf08952c58f06822fac58b1f2d0fd985f2c105638c316f3856a418da1e9d05c18348af18b473915b0876f4120a16830fc987f8ac18b48793f288fb9afe8b36453f8257d163e5a1f151ae487d94fe315745840782fbc197e6b44bda2c78343b3d5b458f868245ad68b0bd1109687cc410e20a090fa88234419821de10f8a87e948a8a65458f0685d5a8a8b17952c9c87ec42fd61eab0fdd831ec3d9a1e0d069685d3413c60b8317ea5d916100208ad0fff87b8417ae1fd70bab831d415da081d12645891612ce1ecd0596829ec3cf615ab0fd5835ac11d617951b515e1164ec224c8ac22dc014190168458f968582c16160b5304e98354c129616731f739abe29f0b15a9046087d44cf0b0c093dc251e16102226acbdc2c28243e615b858f0287ba2d70b094b0fa582d4c13a61fb30f698fb9c19021f890ed4536163e5a1621064a822543f4a5f1905a987ecc2b52099d056092f82c30b7ef90b108fb9c1aa61ed305a98274c10561f4b2d4287c34d4b15a85b942922142c1e4e50b942c7e7c9ca15285ba4287aac2fd61fb115f08e70467c2172cba42c5e5412d60b6b0f75831ec16c233310ed0522163ffe4e512842c59fc3bce2a8d0adb5fc16165a09cd3a825bc1613460c7b053d879ec12f61eab0ad587eac18d617eb0543827ec100e0a3b0fd887b8cf0f20b051bb05d41613460b2d0b9687934c3f239c0ac82c5cb4d20b094d0fd8524163ffe47f9260285f3c12ee16c70b1782d9c1a5e172f0fe787c2419b20953049a8de8c85f2160b068582d4c2da608b30b998bb9ceaf14c058fff87964fdf21e3f04f382cfc3e120cd904a990fe2e00b1f2d06a987b4c4fd20b5304e987ecc3e962de70ad499fe63d3a0c6ca3fcd2fe43cb27ef92aec878fa97f31fff0b1782d9c2d6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160b04458212ceca20b1505ae8593418da095506a582d2c3ea60cd3055582acc3e160d2b0f98876542ec60ad5066a87e147ef14f9d8fff8311c2d6a1da6b3cec2004115a1e8904c487ea2d73b08010f7085d5c3c1a1df4b1cec2f443e5a1ea30fff87be43bf20bc705cb82bdc11de081f0b0f8347c2e3e1f1f0473827bc2d6a0953049a91dd419020865224e8357416ba1e03063682fec3ff6094b0f5582eac16a60d7b0acd8574c1a822a3105f082de4175d449d864a8aebc3c161f530ee982dcc3f960d41067482f843d8a6fe0b78ec2f443e5a1ea324d6934743df21df9050f85c7c13de09e9049a835cccf020b53046e82d74f6714d1d8f9687a8caf5a521d045e832f412c6093f049a928741ae60b730bb987dcc16a61f530b698274c1aa608b305998292c1516507506405287613d208c50b745487617a21f2d0f51911b410ca536d340e826343b1a097f24ba85d5411ba774cb40ec7a8cb3da45ed0ed185cfc126a53ed36f6834cc16661f3305a987d4c13a61e7305b9858ac57ce0ac52fd654fb6181209c50b6297eb458224374b6f6c2f443ea2558105a9822cccc9945ed8f9688584b5d959ed85e88252c16960b530669835cc1116084b0559825cc3e161f3115f38302492da090522c056bb681da0b530699835cc2c16082b0f8a83254126a74ed06628e45ae9db1f51331a89e04196616b30fa98274c14160b2b0b72879d4f44940ed85e88354c11661e730b8587cc41812496d140796bd43c161d950fa98322c1aa9536d85e887cb42b5a0b5d24ba9f1b416a608b30f3985c2c3c561f310604999b492db09350eca998d416661f5305b98322c18962be70baa959b6120a164cb336c7a8c951a2baf0f059e8943ea61f4305b985d8c120a2be6be36c7cb42c16082b0f8a85a74b082646d8f6282c8a88db0c8106a98234c16a60cd30519834cc1ae60973350a8af9abf5b1f2d0f518340c16060922abd6c7cb43d461e053ad6857a413d20a59065e879a43ce6097305a98334c1a6608d334d65d6b61ae60b7305a987d4c1aa60b3334d6dd1e4190149ad85e887cb43d460b8929e6820c418621e050504950b4b95a08bd0556824fcf79a093505a98354c190208653a3c913341aa95cad8f9687a8c3ffe4a2d068182c0c2d5a0bff057f8285c2e7e7bcd04a985ad4126a0b53318a8354c3ce608f306ae8320410ca1e410f249d1e416de0b330b9987ccc16f21f530b698274c13660b7306458342c2c56167106aa82c5412460c4d056a85b542b7e1f450f6287ba43c1a1e690b96826642cf615c905d58566c3f514a2dac7a832041aa61ed305a98274c10567bcd0fa5823749ca1542d8f96826b42b5a0cad05ae9ef3416a60d530f158320410ca74790b9987ccc2da609d30685858ac8c4a1f14bde6c34cc3b6674790468877842e9153cdac2682f443d467ecd0f7c877e4143e171f04f7824d48eea0c810f20835245482094b05a9834cc1ae67f0cbf66c7cb43d4678cd045e8258c1746093f049a94b3416a6088b04258593416a952cd85e88354c11660c810f98821943c820c0906aa82344899b573906455e33617a21f2d0f5199d34131a1d8d04bf828fc92ea0935046e82d54ee9b0c6d15648222ace9b0bd10f9687a8c8c9a0d0305818768c2e7e093534a682d4c1aa608b3064087cc410ca1e41060482344d9ea0b32b4a6c2f441a66082b04918271411a21f510f208320411a60cd30559999362e221f30a326c2f443e5a58f506408354c11a61ed305a98334c13a60a33069982acc3e961f3106368302412925da4ac26c7cb4135a15ad065690a3413de0a3f2f8682d74951a658d0640821943c821f150b4e9363416a608b30f1589e04f44a0c090b158234413a61f32a6c6c34cc105630290468596363e5a1ea306a98234c4fd20b53066987d0c2d3a0a330699876cc2e560d2b0f8a85d8c10ca1f95350a87e4ccca21fe2a546c7cb4501e08950b4e89fa2851b0bd10f51824d4e61a1ef90efc82d748eea280f06408782c1a161e410fa985b4c16e617333f86d24c43dd15f0d85e88582c1a160b530b698354c11661733064087cc43c8226acb986c2f4416ba477524ba8a03c1902160b06858790416a616d3045985cccaee9590d8f5187ffc2e9e0cc70b678325c119e0ccf042782d3ce3b21e4f06a78763c3f1e08970fa782b3c12a6093523ba8320419420865200682d7416ca63391407934e44822160b05a9878acf44a1f430bb18578c9af1400d85e887cb43d4609a32c7a91bd4b5ea09bd05de876f49a720c6d06ae8252c16961e0305a98334c17f617fb0ae982acc1a561eab0ad5835043e6217630bf582a1c170e0be1067882c4c3dc6178f04a787ec41a9a0c8512b751bd62bc276993a3c56bd63e5a54f5063682374c672280f12378782c2d066cf58fa98322c18964580aa7ac252c442e0b53048295602b1eb0bd10f96879041a9250f586368252c16960b530669834cc156674792bbac234418121f30a3bac7cb43da637a304e982d7411ba34f0a9bac5b74c6eb1e5921da50dd617a21ea30ba9832cc16e60c8b064085ba410ca1df90faa826343e614975851f824d4a0815175bcdc822b2c2eb15a10478505d63d9a1f7d1fd3579d6115a1f9d052e8580aeceb09a3059685cb4139a2620bd3ac25ac16d636a2b53ac2f44b0ea42750f98884b4b08942758f96822cc15660b53066987ecc11a60b4b0ad48b79ca7695875993387ecc16a60d5320d8541d617a21f3106048234412820d5504aa82ef42c9957b58f96834cc2e660b530b698354c12960a73357c54ed65e420c6cb1dac2c34475943b585e887cb4a52a08d5355a85c043e021f610470878c4126209d7041b85d441a6617330f9982d4c2da609d304a5829cc2c5615a916f3831b43d3a6da4b55ac2f443e5a4635055285a943d4a086d0fb782e7c2cbe1f5f0f0087ab43e2a160b0f058242c1a160b0b05a987d4c19a616d304e9822cc3ce61e2b0b1982dcc19161fcb0ff985ccc145616730ad4876a4718661350fb4823a42ed21e690baa87c64d26a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5306698274c1a661db306b982acc12e61ed337b197d8c57ce0aa1065087cc4425a0c80afb1d63d42e916f6384de881f29ec71e792bb15dd8e7a8246c2abb1c2f4411ba0b5d22be8583412960b4b0fa593a8c16a60cd304e9834cc1ae60ab304b987b4c984608d13f3183004162264a10f98881f4154209bd15f35f98e17a20c810af0999329cc70bd10f51826343b1a1fbf043f8353c18de0b79103e8fcc48afa09bd05b08252c3e420b53044585d543c2a0b54a231c34dc2c9e178f0b468e23290c73e290f515c18e1a9e2ec90adb5818e3e5a17ad31515fe8e8afa2ca11bd65be8e17a21795045987cc410e21da0a3d1c22b413460b6b067587aac18d679a2a9d1c2f4419420aa119805f68e115a09a305b5833ac62e21eab06358763cf3470d7b05438301c6b5149a3852c8fc8474c21ee8b0d1c7e2419420ce8bf51c7a4c71415ea38ac595a8c3b154ea384a582d2cad470b530669834cc15664c230fa85aa8e3ffe0d350eca87952a5470bbd0ff158a8e3e5a1ea30fff87eb412060d03058185c0c2cc61e6305d387e9c146e098f044f8337c16fe1dff0b5682ffc15fe0a1704a987c2419b216b53c9187f7cd6470b0d04008f50455827523063d859ec3d560bab0b558de12ea470b2d1ce085cb2ca47082105e083202f2477123043b8bb242dba0aceb891c21443cf27422b091da88c15660cd3046985b74f3860acf0fa882de416de0891336183202d44716dd056782de416de622385e89308c11a21f510ef0999329847678505e85d08e2dba0acf3ce19a08cd27a0b6eac11c224419016823b3619270c978637ad06a985d4c16a61f530f79820ac91860bf30491830143e8a17d9062885ae297871f510adf9570c16a648c305b482244d70666990f068fe02ab870d5304599fd0c190179c385e883024141278c2a4e1c34cc3e660b5304e98354c3be6162b06408248c11221f450b5c59b0e18426ac2a361dab742c060cfd14a45ab0e17c274c3059987ccc3ea609d304f9858ac2fb20ac504915d30e17a208d13a3c83024f18709c50f9897e64bf5948c38ed987bcc10560b4931ee8248afe870bd11096823443bc21f30bba1d15f49ca1574386b082dac11d61eab0fd582a1c3cf629013f8254d0e72f23ca8b1a1c22b41346176d0fb682af4d9c2207cbaa1c7834fe0a0c7b053d879ec3d5615ab0fd585fac3c7609bb04fd8201c3f621e0304a6879c4d9722635053a5190e16d608eb0f5587eac2fd61e7b23c187ec2c487457d0fff939443d1a1f27066b8583c3fde1f9f05df859fc1afe1de720ec915e412a60d6105b5823ac3d561fab0bf5879ec3f6208bf23c1c25343c1a172cadc1dae743dad6b838f9687a8c3ffe477d264187cf4117a096306b187a9c3dfe15ff0fbf87f9c127e1e2f04a985ad419b209352f419dbf4a6ea1f4eaf41c2f4415420ca106408354c2ea608d305a987d4c19a60d330f4582acc3e620c090fa8827c42de20bd4a641c2f443d461fff3e818598c3cc60bff050b85cfc165e0cd9049a9db742dba677d3a5e82a8419420c8106a98234c16a60cd30699820ac15665fad0f9882714cc697d038fff9c00c3c6a0935049387cfc3c7e09ef051f87f3c13ce0b3f066c8254cc8066e033b7e98dd4cef96e038f968295418aa0ca106408354c2ea608d313f482d4c3ea60cd30b05820ac2e560a0b069587c54f18a169d0b725900e2dba457d33be9d2f43e960ca111605c00e17a26dfd0b6e915f47122677d04a582d2c3e96797d05a98334c13a658fd069982acc3da60c81045083284148215cf2bba5b7f63ffe286f2b7e82f1c103e0d1f0f8f8239c2b9e09ef0b5a8254c19b24775064083284edfa63750fc75dbf61952797cab7ec2f44a1fa0ca91c489e5f4b1fa64fd0b058342c16a616d306a9822cc2e660c813a3c82904aee964fd8f9683254951a3464ac7ec28fc185e4775065083202a1fb0bd10f5199df4920a158d0ec6858c410c64cd9051f59df67122590ca3bec2f443e5a1f6104708275c106e09570ba8824d41a66173305a985b4c12960d0b16d1915f662c21f2cbcbec7cb43ffe74bd0be7825dc2d8e0a2f0b178773c1a5e172f054b824bc97f20b2f0ae7878bc185e0b670fe78254c126a4775064082194a57a46f5383e82de4e0f209cf046e82d7417c20c6d13dd83502e0fb0bd1356e9b6f4192a2baf2d9c8582c3c160b530fa9822cc3ba60c8b062587cc41a821f55067882f84189a082f2d5e85932db7b0bd10f968357411ba0b5d0f01831b4137a094b05a582d4c19a615d3044582acc1a821f550f9882f84189a0cf1041795604b57b09cf0f068278cde0a172ca95ec2f443e5a1e41371e9d94411ba0b5d287a5d2f63e5a1ea3378e85cf4137a0bbd0ede9a0f43ffe473d05ff82bfc142e173f04a985ad4126a76dd06ae881f28e7b1fff2c1e924f4178e0b97057b823bc103e161f068f87c7c11ce09ef0b5a8254c8eea0c810f2482ebcd27b0b791758524f6c87a0865371e9d94416ba623d0ef3963d2dc7b0bd10f518782c1a161f530b698322c2e6674792f86826343b1a0954b11ec7ffc1aba0b5d2c7a82efc2cfe41d904a9881f2c87b1f2d06409b7747941583d8fff940f2d07b1fff31ce9ef74a07b1e35049a87cfc3c7e0d3f04f385fdc133e0b3f04a99e10440f97bddbd6e832043da609d30fa590f748bb963dd856282f6287bb1f2d26ee831b4dbbb0b5d2f6e537763ffe0bff057f8254cb3b945dd850b91dd413cd59dd8f9687ffcbdba0d5d05ae831b417fe16b5103e57b76edba4775051f99c42edbb1f2d0f518340c16066314bd6ec21948dea72dcb56ec2fec6e621ffab96ec2f443e5a1ea3386e90574131a1d8d04aa8222c19160b530fa98252c3c160c6d05ae9d942e1bb1f2d0f5187ffc12060d03058185c0c3f4e0a3704c78337c3bfe0bff057f8285cc62a09530b5a835743c060bfb0ffd87aac17560d7b0acd8a8c416f20b6f060282f8417b20d410af985b4c17a5415d8f9687a8cb4ba0b5304a5878ac18da176305ae87d0c689d5a5d85e887cb43d46) (ReplayFast.packedGroup 6 0x4863381587ccc13a6162b39e55c0aed8f20bd0a815c2f443e5a0d3304159d1e4dd721f31055985acc19a609d305a582cac18da486339e5d850456c153cb86a991ce4bab23b48bee5cbb9c2e661f330b698274c1a16162b26395172e3e5a0d330b05820ac3e2a76cb1773832cc2d661f5304e98282c16566624bb65c7cb42ea627e90fa985a74141616e4b565c3204e6161fa527f954b2e3e967a7304e98219465815ccb8400859d4f296172106238258489970b6b047587aac3f560a870f3d82c9cc19709a30f0685cb4165a1e4d14ea53d2e1aba457d31d991e8c2c060d4b27518249c67d26b830f3e8eeb43ea60d11049a833042e8271110f4585f543e9a25aebca5d1f4cc216424b25259052ae2971f2d0fae82b7418d9414b85e8915f412960b4b0fa593a8c16a60cd304e9834cc15661ed320095292e8afa089127515492ef3161e0d3f825092ea1165e8b060082f443e5a6d8b2a25c24d46f4663392d9c85d94e182160b068582d4c2da608b304a5878ac2e664c233d1282344425a1f510f98823042e820c7105389b2843f4a0c6d0fa183274fa816d8b8f278279ccbf2798b061f878348bf1798b863d8dcc42cf5698b86998582c10561f150b9183304fd1709c50fa857a2efa06408b2745c7a8c126a37a3319c96ce4e1820c810b058782c1a16086505a987d4c2da608b30f158322c1896173326119218c11a274790b9182904984a1f54a845d2414fab2408b84f3997e4187e6f0b8f06917e4ee170c7b0f3d87aac3f5617eb04759ac2e3f624b0b8f5082582e6171f2d06408354c2ea64ff305a987d4c195a160b05059942e2dca1f14a285c24d46f4609352d28961641a16395710965842e3e5a08d50f66921cc1aba56730654940ccd3e61fa5043293fcc190270f33a39979cceca60aaf105187ecc16a6094b06368d914e8e60b2d2f399d94c155e76b90b2c893c46eba71b9043995d143ea61fcaa7f9c7cb43d460d53046987b4c4fd20b5306698274c3b661fb30415834ac3e964863063685c8cebe71f430f4e85d8c2b5209a90f419f542d3e771f332399e9cae3e70bd13eb99c3cc6c8a7473069683134bce60b693b2982abced72165933599d2cc137a71b9064096ac414064c233a3c87ecc3cfa1f510f9882d4c3de216f10f39823cc2cd21e98b879d5f4cdd3260f384568268c18f60a7b0f55856ac17360d7b05438316cc0e61fed050185bf419fa0d690f718221452497d73845683004c2e649730bb385bf414061fed1fd387aac18f66e98a4b9dd1ccbce676530557585ce2cb26e733a599c6e2bce7637504175b9ce2cb26e95127887c52ace7707306b39d1cc129d7a738f968252c1a960b4b05a987d4c19a6160b04158282c1a564c73b31287c52e8e71e0d17f0551ce3c561762b239c252c9d460b5306608582c3e294873bfd99c1cecd326d93374c581ce115a417505765fecea0661e030b019bb4c137a1e7d0b7e833f4e66643b331d987aac18f66559059658ece1af64532a1d9d8dd43d9e16593b5c97cccd36674b333599c6e49846633304685a6ce12960d4b0fa582d4c3ea609d30fd98582c14161ed31bae85b94b63166b3ba5996ac4e3720c810fd9821cc9846086505a987d4c11a2170b064582904ce7174b38f968354c11a60b53066987ecc10560d2b1bae876a490c60c6d0ef685c8abe6720a305e487ecc16a608b30f39823cc984616690fa885d042d317333bbe985b74f265633385e88313414e20d2d0f98831ec19e21eab1cd0914ce150e24c8bc99c763c171e0a5905ae915f412960d4b05a587d2c9d460b530fa98334c13a60d3306b98222c10960cf304b987c2c3da61d95321983204e8f20ca12c7a920ccacda2be6b219d644c11821741370983514133148338432832842ea950338bca82fec3d5616ab0b9d822ec172a67d2bbe9c5b741acd57d3b1ba82d9acfa74c19040051f4e10020bd10f5185e54131a158d0ec6830c42c6217a304318779ccb2608d50f669364cdb260d4f2ba982da4e5a66ed305fd87aac2d56173b045d9b062dda708ad04d18780c2c060c7d043e833f43efa1ee332b482bb2e5a720c133a99d94c2d5e76b910518596417921fb305a9879cc11e616692069879f4153216990ba285d043ea140d384568280c3fda3fa70f559aea4117d5753b1ba830bacea70b6934299d94c2d5e16593ca9879f4aaa60b530419879cc11e60c610b34877242d3155538fe987ecc11166c52bca9c22b42f2a0a030ff6831f47f4e1eab0fdd831ec165a0d2d0f069714aeca708ad0bca85bf4140643990ff6831f4165a0d2d1fd3878343d561fbb2e29d2ae42e996c538f968dd742cb20c6d0ed482fb413da16491ed35a14e3e5a1fff04a58352c3e96286f05a987d4c13a61fb30b058222c13960a0b0f6996c64190216e5060a832b4133a17bd04d4859042ea96d93bc209dd8a9b270d5d0b6e9dd8c1a9d6593851f824d48eea78933e818320416d208653349835748afa094b103e82d4c137a088b0f2a59a4e3e5a1fff319c9c3043c160d0b0fa985b4c191615cb0b99825543caa0a410bde823443dda09c50b915e24e3e5a1765218998ce4e1824cd90b058342c1a9e0b530b699ab742d16094b0b998b08413aa15d50fd285d0418da1f51064e8c0a286270d5d0b6e915f41a9e0d4b356e87d4c2c061e8b0f3e82752b227094b05a582d4c19a60d3305599308cfe857e1385df8979c8af96e13aff19f04a9c271e7923be5d84e15b20cb8ab09d3a8c12960b4b0fa585c4416a60cd304e9834cc15661ed3222c5f04e17a24e633bf19804c3b72681305bc879bc3d2e09c73cf15a04e17a208970fa78231cf3c56013bed18358280270c813ff1dd1e4cc995fe384568268c157a207cbbf1c2f44dbc60921059082a9c1402207d04de8237416ba457d32508252c6b4209e8b6f1d978c8dc60897349e87a5acbc71f4f349e879baf3c7457d0b068252c16961f4b05a98334c13a60d33055987b4c984637ad0fa899b8e8362664ca371c2f44ff461e79046e82d748afa160d04a582d2c3e96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3f0f01859e4abf659fabafddf3ec2bbd55fbae7d8577c126a160d3d7d567ee176e46fb3718527ee3c560d2b05a98334c3f6608d305a59c52cb5614efb849c96bec1a7156fb8b1090c52cdf70987126451bee178a5f38bd7dc5b74ace15afb84bc85b62d5f708013e7d8307c40fa70fb06469ceeaf9f76b232a3d573eea4a215e532dd82434def60d60b27dc5fec180e15ab0635835ac19d63316b87dc20041ac20b6b37bd87aac2bca2388b7bdc22b42f2a176b0fb5856ac17561e3b059d87a543c3a1e64b9bddb2e49af5537ba3d183582c6f71789060287f62faf71f2d042487e2445414d7b844d8336caaf7535b069c595ee3c220938a2bdc23fcf2f737210f8488302d2f71e3d20bd823fc102e1f092ff1505eef4f6527b0bcb85bdc183e0ce70f8482004161a73babd3dc783c2f7e0be70f849c8ecec81527bbcdd87b5c1a1e17e72a3d824942c120909325d551ee88f65bbab23dd5b6c2c05447b848682afaf0f717950fd885fac10360a1b0f5582eac18d6096b05b582fec2ef6098705b08780c2c066a3b0ed056eee877653bab5ddc26546e320800b9ddd0eecc77553bb840098eeecb761f80a1ddc5aac10d61eab0635834ec17f608fb2a9d596ee2bca2da506b05e6ee100208ad3f5d87a24131209670f849650410d17ebbb65d8299c3e12723b05869aaecc1960a873e9d87a1ab5771e9b06345aaee13460b0d159485cb4165a09cd1c508584c40f96cbbb05d878241a120925325dc7ec42fd6081b0f5582eac3d360bfb0bbd902eac177723b2d9d502ee88761e02bf9dc7cb43d46094b0f15831b42d061762b39dc2f443bc20be1198056cee161a172d0596827342b9a7d1b1f109f4ee3d560bab069d82fec2ef6553b8f0188eb42c05453b86a9877cc48520c80b49dc5cb4165a16133f51544ee17a20921069082c84158e09c70f63830143d0a49a2b31dc271498465f990b91568ee17c20c80b51dc22b4735209a2b91dc31ec2cf61e7b0f5582eac3f560d7b059d8201c3c0663b50b01510ee115a0c690534979d4123a0aecb81dc7b9cb9965a5b22be82de412960b4b0fb382d4c19a60d3305599888af7b7172d05968253465514bdb8fa89c0acc56153db84a582d2c3e964ea305a98334c13a60c91069982acc3da6702b06405676e3d9a0b0d05965276ea3b6575306a75476e3e5a1ea332ad8340c1606170305319a56aedb753750fc755b6e684a0bfab36dc57dc14ee53750f3b56b6e189e0a9f29ba82f3ae5b70c7b0f3d87aac3f56080731d95736e16d60ceb0f55831ac180e63b2b26dd7d6c8afa792abc6dc7cb42eba0cdd06365236e1002172104b05436e15da1e5d0fd45036e3dce735b38d257d6e12960b4b0fa590d6c16a60cd304e9828241a660ab30f699caaae6b7606338a554d6e115a091d0b6450d6e17a20b4b27518334c3e2232c8baadc8304ab360d60b2add696c3c5e1f4f0f2c9aad2d2b753ab3ce18348c1056162b05a98274c1aa608b30f999e96c16de0b79177382b3af4b766c32ae15696e2f2a457922cd8279c3d9a4d1b245582f14fb360d672be999e6c17f608070f5587eac2fd6173b045d82a1c2f0e1e7b0fd882e54ecea479b067e8764c2eea1fd4b3cddc3ccdda5479b84d182fec100e1eab0fd582a1c3cf61ee306a6834b2fb370ca930cc5766ea2ea16fd0576835a45249559b85b587aacc765459b8bca859d4f936170d1ed69db143c9e490537859dc2c165a172d3e8d827343d563e2105b587eec17f60bab0bbd89d843c060c7d258585d32f937794b2a4d830fcde16709b35c15526e3d9a3645059687834ee36094f284d9c26e18025eeaa84ddab2c10ca45cb05a98354c11665b9917735dc6e3d460b79043796e64c44608b30b5982d4c13a6082b05958c38c81717d1b8bf582a1cecea1fb0a68dc5c34ed89751b8f2c97992aa371fff062c85c94712253eb390d9686c8a165e1b308dc7ffc19fe0cd90bf35786eac3617ff0baf879fc8435561b866c85b9c17ce16172c0d5686e3ffe0b1f066c8339ae4371fff05478336412cd421b8fff9606c3fae09ff060b82d641a5e42752bda884b4d9d5581b85e8833641ab2175905338279c2bce176705b387b343c1a76b9213a82cb4425a1f31063d821c43d5617eb389554fae3ffe0c47066c8769afbd708010456856943b4a099f3da287b34165a0c7b0f55822ec106949eb8f06832fae3d763750497547ae3c1a1dbeb0f5c2f44a8961f2cbf75c7b345fc15eeb8f969f5ac19ca0cc12751831b43f4a5b990fa885d4414124c23045982d4c1466698b04c182042d9d71fff1290821c4e25609bf0bf58286c3d560c6b063d8261cc19550eb869985ccc3e660b530b698274c12961e2b0685858ac90c61f150b9182c8c3f4a17b30b39944aac6d708912dcc87d42fad7516b3a359308c11660ab30b5982d4c19a609d30b05820ac16960b2b2335545ae1a6617330f9982d4c2da609d304a5878ac1a16162b2335d71acf4497a6b8fd9926643cb215a8a535c330415821f510b629308c7eb215a8ae35c7cb43e2a1fa51d695d1ae11221f50aa35d15f412960b4b0fa593a8c16a60cd304e9834cc15661ed3261182244f7556fab8f5d826ec3d5615ab0543829ecc1957bab86409d1e4cc6a3740a5d5c7b34cd320b2ca9d5c7cb43d4648ab068182c0c2cc61fa7044f85ab42b5a0a173ce198a8c1a46082b0615828ac2c560b530fa985b4c13a60d5304598302c17660a73068587ccc3ea262ab3955dc0ac6ba20c80b155d32acedba0c81049a82194ca154cab860082304fe8615bf292582b3c13527d510ad4522ae13465ccb05fc87fe42f8e1fef055887ac419ce3ef50bed87f6c18761eab0ad587eac2fd60d7b062d8201c5852084f0b6e914ac524a6073323c994ae8a164e8aa295d8dd43b9d792bbf15928aab2570a410baa5a4ae2e461ec50ed45c4aeb2721fb0a895c7cb43d4675f306365f8ae3e5a08e506488e7449d465ea30fd2831b43d6a0ac3154882dd294571f2d29e58320410ca39d10fb2940ac16a608b304a5878ac18da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x703785e887e24194277d728e3857843e6209850b5c5df5e14a20d410bd287ed4a48e0c4d0f02859c297af0bd127519ff8cb04563d78f969895ceab60d5730ab9555cbeae17573dab99b5c1a660b330f9982d4c3ea609d304a5878ac1766162b24319e8942e461ded289559b5e3ea208d1366b82d4c1aa60c812285823043cae15a9310b87964152d6cd785e8828cc102217d12c2c8795cc1ae0c8104609885cf4d62de7054b5835e9fe62de7310b82a5abeaf17573dab876a43cb20a973eac9885c3cad7b578fd9829cc16a616d306a985ccc1902450b10968795cc42e0a970f2c95e1aaaaf7d590f2b9c55cc9721da90f2c9485c152d71578f2096e6411a161578f96827142d8a4c23331d822cc15660b53066987ecc10560b4b0ed4856a416461ded33fc5895e2c1a4a170bab82a5cdf561e592bda9345ca0ae4c230459909d416a61f890fd9876a2a0af5497213a9659cff2f1f2d0fd9821cc18e60a7305a987d4c19a616d306a9879cc2e16094b0f65878ac2c660b7304058322c3f961f2b0ff98262c14560c8124319725c3c0a0aa10ae29545c10926517063683194a52e0a4d05de94a8cd5461ee9061182b943cd208990ace54a5e3d46176305c187c4c3c455c9785e887cc410220b1105a85525e3d4609a30fc4832843b521fb30439831cc16a61f530669878ac16e61ff324319545c100a09050bb182c4c3dc60a870f5587c6c11b61efb05fd8780cd972535b049c5345e3c9a1643043a5545eb22e15c4b28bc7cb41aa6094b29da5645e3d4633791151857a2e22f1f2d0f51834cc3e660b5304e98252c3c56162b24318c38cf44a17232d0bc5d8c3e863410a50bc58343cae52178bab9885e115a7427306582a1c2d0e1e870f55856ac17560bfb05dd85dec3c061603043e82bb413ca085d2dc15ff9e14a25f86aff3c7aac137a0bfb0f015df9e17a246e73c6d8337412960d4b05a587d2c16a61f5306698274c1a661ef305f982acc3da662230b118288c83ce51c705f0877846ef21f3104c287ae283cf0bd10b888224414a21f3106408281418921fd8a373d2d9c8ece5f67044894b9cc9726b66a973c59442eae6fab2cb387ecc10e60b530fa98354c11661dd304d983204a48e08a1050295e9c2ce217a5062687ed2becf0b512611822cc2eae0b530fd99659a8ecf17330b69829ccd6cf59670bab52d9e17c21de10bab9659c3f6664b905a9858343ca20a512d338795c1aae72db2ced5659e115a32671a8582a5c2d2e7427306582a1c3d0e1eab05d582fec2ef61e030b01821f450495a6785e88354c2fa608b30ad9832043e621fc90bd0826142d8215f104b287d34165a09f5063d87aac3b754867850682a44a7b678db27a396e64bc615fa78f2c8e30c2f120c0519bc55e9e18920d40b3d3c7ffc111609cb0bde87d52d74f09172da29ce9ed94e2a0ca9d3d236c16d608eb06759736c8f461eab0fd5831ac2d8e0a870f3d8301c3cb21e030b019da9c161a1e27375387c34128d6ea78428829e4be0d76a784d185cb444420b2ca353dac8c994e1ff52953829e42c1a5e26a953d0a9cb94e1e16a153d729c2cf244a6ae53c59e455196ca7843c8aa32994f70a73453859e4a8f244a78f9b85edc2b6e77c6b453c785c2cf25478b853c2f443e5a0851053c9789c2c42755b2e9387d8411c209d704ab85d44126a0d330b9982d4c2da6094b06859c52c5b455d27a6939649ada4f55c70b015349eca4e1e2f0f2c97c1aca4f74270b5f9e49e3c1a6126ac93d589cfc4e742730939449e3c1a1deeb093c2cb42b9a5f46bf13ddb6c2b9d5e278b778595c3dbe1ddf3be35589eef8e42270adb8aa342d1a1ff50f6f85b74a6f673c706175089eb04e160d359187b7ad84f0b2d0ae69eb1ae84f0c7b0f3d87aac3f56080720835609ea6f60c2f0f2c9ac8c3dbe16dd2cea5009e3cf61fab04038780ced8e1602bbe3c8304b78d57c786898290c15d947c7859685734fa355bc78f018580ca8f253c6b9e3c7964e34953c7ab2394decd6460b370f2c9d71c3fea65c6bae3cd914ab8f7f053ce35971e2d6e45c78b6e9c692f38f693b04d15671e3f660b530f39823cc7acd51c784a582d2c16a60cd3069982acc98460b50bb63c31ec958e1eab208351b1e3ce20a74bd63c5cb4c196094d19e552b1e18f60a7b0b3d87aac2b560bab06bd857ec150e09fb0f838eeb4d972711106515631e134617950b9682cb42c26174d166087aac3f755f47a3d19001cd6154f47a9e587cb48a8e4c2325ed834cc2e661f3305a985b4c13a61e2b0539858ac90c615a93d12895842e461e9d3f9d5151e3e5a08b30b5982d4c13a61fb3041582cac2b527a2515b09218c3d3a20e10b915591ea6f6755b35919a91c2c424b86b523dfe1c3fea160d3e235491e17a24c23159687cc2f88f57430b6f5711e17a2178906028e30c67ca1fb304399e264e3720b530fa987cc43ce60b7305508af9aff0f610725c357e1eb2265a3ab7c3dd50c8c860b60bbc3c78342dbd578785e895ed4d4ea1f893a3c883643b514b878b6f87834ae8553878fff87dfc11fe0cff057f8229c194e16d70f6b8243c103e0c5f05df85f9c9e0e092505848582412120bb70fd885fac10360a1b200387aac17560c6b0b1787a6c1a760bfb0bbd8261c3cf21e030b0189324775a09af052c910ec2e9e5f070aef911ec47594887869c858e4171216d90b54857242b715f078b6e85834adf54f07b503821c4d60e7b070f3c82edaf60f2ec90b3c85d3ad60f73071f5182edae60f08512f039d7ec920e160d29bd858bceab67d03060097bacfc26457d27b18331452394907a9bd9d56c2c1a61078b6e92412820f0d7b05439efeabc0f75fb1bd68354c3da60b5304e9820ac3e96160d3ba15a81e97f6174f176482edc3cf250070b069601cd80f37ad2603c354c3da60b5304e9820ac3e967742ac03d4deceab64c8305a094942a00f697b0aef5801e3d566bfaa003c5fac10360a1b0f5582eac18d60bfb0bbd8261cf7f71e03351d8580ad7f717953d3a52feef0f6537b06789d56cc9f6) (ReplayFast.packedGroup 6 0x1fb30b05820ac3e2a7b1f0ed4879049b1a1e750ba85ec7e2d8a1ec50fa8879d41645731f86408354c2ea608d30f6982d4c3ea60cd304e987f4c1a66160b04458212c10561e4b055987c2c3e965d2f0eca85b34cc3e1fa5161887d945481661f8f9687c54be8a1f650b5088504843e1eed0b2685d52843f0d230b91879d4fd156c1f86008324411ca4def0fd29afbcafde0b530519834cc3f66082b1ae885d44138a16c5040885c8c3bb21da8abf7c562c2f16164b0f5a85b341ae96bef849a9084462da2a410b0582b0c16a6158b0bc58c39a9bdf1f2d1ba48ef246b92160b068582d4c2da617331ae8827142d8a17230ad4876a43bda6516a777d449c10027eeb04f7824d48eea5a51319c8582c1a160b0b05a985b4c13a6168b0b258252c2e661673056696ac43e5e476f06009b7f4cede0c7b0f5585aac12361f813b85857342f220a450ff859dbed84e1deea3b7c32042eca61310f968bc6c2faa0c29064e991b42b517d6f85e887a8c8cde098d0ac68763410fe0d7f0618858c42f460863311785834aea60b693b37828fc9a3616752b375d9be126a4cd8ab37c28fc3d9a72d2a337d01bc3fea51eb04568268c8af2686f055e87af46e420bfb0bfd87aac2b5617eb062d87ec4e3d6586f8f828efdad0df69af2d2d82194126a5baf064a501bee55e73af27d79bebe2b9a2fe0a7d7dfbacd75e1f3f049a85834eca25baf9bd19ad42d75f160d3eac9166ae75f372105fd8201c180e1eab0fd5831ac2fd61e7b067585cb4165a09610bb889192d35f5caf2d2d526be2f2a0c7b053d87aac2b5617eb0f1d826ec3f62094d0b3285ed2cd5f15cd0596831ec3d561dbb1cbc857d2e55f160d2e57932bcb4b67eeb0f9f572be126a450b1f63532be6e421ebf05fd8201c3d561fab0bf5879ec2e5a0b2d04a689192c15f622f13b09fcbe1af6177b3797c7aac17560c7b040d87a1c165a7675123256cbe3ffe0bff0beb8347c16be167f0f7f8c77cda5d5d2f849a8de8ada5f160d0b6e87ffcfdd67d59059f514be17a209a90fd9829cc16a616d306a9822cc2e664c23292382d442fa2089114bc558be3f4a08651bbc518be13c2673b067887ec4129a1f050f50823c2c45f5bcf32678351c2e8e17170f3387c24d64615f70b3c920bc3fea160d27e7520bedf9e36c90f1b85884cdb674273c9387fdadf9f77cf27e7d729c3c6d77cf842885884f79d67cf84d48f32411297bcfbda799b6ab79f1f2d055285a943d4a1fc7061387e5c18ae1f6f05cf82b9c3e126b23054f859e42dba71cf2a6785834839d71cf8ffa9073c3e1a0cb6a0e7c2f442c42755b0f8a87a7c2c161e0b0685824d416a61f530b69822cc2d160c8b0b999308c87ca08d10f98831c414e20954aa67caa34196d64cf85e89cd3c16021e2106988211c148e0aa705d387c24d646162735a7859e4b69e160d0b6e92d3cf69f7427309356d3e551a1e46b5a7c78341a4d4b4fba8d82b1ae69f1f2d0f519f13c1a060b030b818298c2cc61e630fd3820dc146e0a170f849ac8c3fbe564f0ffa9818c2cf26e4f0f86821dadc9f08510b1085c34d2b5564fa1278214414f216210b069818ceab6695b20139b09c2b7d424fae53821daf89f627706338299c11ce1de70ff38311c2cf24f8f05b39001ce84e404f2827c78241a121fb0a027d6444b31d7f8f8f868599abf1f4579199887ec29f1f0b690f2c93a3c1012698f0ffa88634c71e16670af385e54891d638fa611835442ca21e5104599471c16a678db0fd9876a43f124274acc7db09c2bcd698fbb4792a3cad1d718fa61182acc19a608d305a59948cf1b66156a747d4a3c2bcd768f858695a3e3dce7a8f3be997ddaf51f1ee7206d8b2847dcd4a8fad9d90eecdced528f8bca927dc3fea5c0f10c691c3c8aee1ee70b108599c891f6c27063d829ec3d5615ab0bf5835ac3c36770f061291bec129a0a1130ba5dc3e3ba245d13387c28443f61470fa2bb87b9c2c1a16672187877442ba20a1110c250c3e3d460c25237d85de4efa6094d0fb38c99c2e5a3ad50fd99cb6c16260b5304f3878acaaf2176305de97fdadc1f094b05a587d2c16a60cd304e987ecc1ae609730f6985aa43b921fc90f349868c19015c0f8b84878241a1216670fd885fac10361eab05d5834ec17f6177b0b068780c2c0623ad0f7357fde2f120c0521fb9e36c3b525c470fd9831cc170a0b530669878ac3fe648630ae250fde12960b4b05a98334c3f660d730bf9834ac2d520ae9243187c642b8949f7be7b9df4cf1b61ee704a587d2c191a0b5304e9834cc3da67af72b3b915daf5ef4577049285c24b9ee16670fb387d44ffce08d0be7bd0ddc90f15cf78b1285c243c120d090b3387ec411a217eb04f087aac3e3608db0f7d82fec3c066cb92abd57dde3dce5e652602878241a121fb10bf58206c14361eab05d5831ac17f6177b337d50ddeeaee0c8d054687b9c2c421666babbd59dc8aee5e650f73515de87765e76bcbbc31ec2cf61e7b0f5582eac3f560d7b059d8201caa755e77b6139b9de2cf60bab059d9aeeaacef17090f04834242cce1fb10b1085fac10367d3b0f73589de10021f0929d391a9c2ec20ce1057085b843dc20b97066b8775c19626ba7053c99514ee6e652305e08354c11a61ed305a98334c13a61eb30fd9835cc2fe617cb041582acc12e60d2b0fa59308c90c678db272882f44942e09510bab82a5cdf561e593a5b87aa4d56e15c53b5b87cc48faa1f190f345dade3d461f8505c285d8c3cd20bbd05745aade3d4609a3060282414132e1763268b82c4c3dc6600705435d2de3d4617893ebd82124a16e090505c185d8c3e861e22a85bc2f442b8a5297379b826143e616f378550829342ce177378f519df9c132e63d73c6d8252c1a960b4b0ba587d2c16a61f53066985b4c13a615d30519834cc3d660d730bf985cac17e60ab304b9834ac2de61ed326119218c15b24bd7250b8588c14461757054b9beac3cb24d17381b83204b92e1e05055085714a86e1763052694a8aa86f09a3058985e143dc61e69054397f9c3dd1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc91a85952e43f66087306399fe5c16a61f53066987e2419420af30ef9878ac16e61ff3056c9218c197255170b88878145681eb41e2a087b9c116a1ea305869fcbc8ffe0c5906ac85d642ece0b6706028e30cf1321fb306399c6e416a60cd32611878ac3fe6486372a0d7fdc454615c4e2a0c20559282c04174a06e50613460a870bc38c0bbd28355d90b069a1bb92830c5906ac85d642ece0b6706028e30c2f1278990fd9831cce3720b5306699308c2b66164b0ff987a8c3d0a1dc93714857148a5e0c0d05f08294558820c81229d82e845b4e17130666857c3e4831fff7fc09a90483b255d90b5a8588417fe17d706478347c16be1eff60206b10614a2673b0fe482f443bc298410f98651061ad20918f220c2a1c130e1eab0635831ec1436690504966610611660cb305a987d4c3f660bf30ad4826a4168a09d9065c681062b56227ee020c5b742c1a652affc0d72a4115a09a30fff9b1fd7902cc810ffaaee0411060c830bff833654f031dbf156099abc412a1fb0ddc0c7ffd3c021fff45c0827fc19b24caec5c0ece058c02ea00d9c0c7ffc1abac281062c828943c4a0b5904ac833641a5e1daf05ff85f5c1a3e0b5f0b3f87bfcfe5e820104df9b09c18f60a7b0b3d879ec3d5615ab05d587eac14d60b5b06b58226c19b60b3b047582004115a1fff0bca879843b421f810438879c4168215e50b4a8299415da16c9044e87e74faf61dc10fc885b643b920c390f54835bc14e62e250b699948ce3720c810b9982f84a48dc2818fff8f5048ffe4e7ede40c7ffc2e1e0c8f0f47bf8042bedcc8184568268c3ffe86014d808240c3e0608830641830dc3e3e08df06bf857fc2ffe083f3291833641aa608d30f6982d4c19a609d30415834ac3e9678db3d129218c3b7e1723058699abdf602176f1aa087aac2fd61fb104a687845e801fb018f9687a8c61c65a16cd80c7ffde60216570aebbf8042fadf3018fffa9805c20296010fffbf4058c02ea010bef7f4063ffe0d5d7a80ae4047a820cd905af859fdaa01f5018f6f82a7daa03652306a987b4c16a609d3041587d2d7c01b9018fff8ce0416be167f32918354c3da60b5304e9820ac3e96ce00f080c7ffc2c3e0d1f0b77bf80619b27f7edf00c7ffd9c029e018bef82f7c19b27c46e700c7ffdac020bff0f7f93943ac030cd933ff6580613fe0cd922bd69806161a7786e300c3365280186018fffbe0041abaaa01066cac803d4031fff51006a8063ffee4013031af005640317ff04ff85f7c161aa201b13f826fb84032ac13a91608062d566f2f0ed56f00728021f1f046f835fc2bfe0bd12b099e36be803172d043a89a8414f59401a2bd988bbc8031fff0aeb85f5c186e622efc00d7dfc19b2c8010b2b8575c186e7f7ee400f40043cbe08df3fbf82a7ba003c0010481877fcfefe1fdee000dbbfcaffe16ef0f6f8777cc3a261573dff55ffecbfe48feb3ffd15ecfefd47ff99c0988baf7ff0bd1325c975fcb7321f5104689d1e42e2208b90f2087cc43b5208b30f6293a62cbff08ad04d18220c19063645156082c34cd5e172d3482876fafdff0be1388b82342ddff0b41217f9ebfcd5fe1f1f0aff9b3faf5ff16ef0eef9b3fad5ff72ff0b0f9fdfae5ff0801367f82cf481fd42ff843f835fcfefe1edeb67fc7f24a1fe1fb3053982d4c2da608b30b999308ce8d548ffbfbf82c34995d50ff8ad485b14c6d540ff9ed2988bafeff2ea9311757dfe3ffe0bff0bff85f5c1a3e0b5f0b3f87bfc13fe17df30ab985fae6ff71172ae18234416a61dd913e4575fe3e5a64b92dcc856a4135208d10f628790419020d53110282d4c3bda27c8b0bfd8dacc972567f058687ffc9cff36453613826faacff1fff062c82d6412b21da90ad4834bc3b5e17c93ebd589fed84e0c7b0f5585aacbced6c7f8fff820542c425dbf062c82d6412b20cd905ff85ffc2fae0c8f068f82d7c2cfe1eff04ff834bc3b5e160d0b6e9dae4fdf2789938dc9308c97b66ceb1096965e2877f08ad110a8fe9abb7f1f2d0fff934fc11020c8905448345c11ee0c0f058785c3c191e168f0f47834043b5a622f06ae826a43f660a730b3982d4c2da609d304598302c3c561733051582c2c9846160d046887d4413c20d1105489218cf44a66db0b9185d0c1506433f04b285b94126a0c950bd287fdc3c1a6fab3613829d418f6094d0f2687aac15761dbb1660896ba867f67cf049a82fdcaebe1ff6a69fc7cb4b65e603f055285a943f2e1f6f05cf8597c3cbe1f5f046f878043d5a5bcf06ae858343e2a160b0f058342c16160b530fa985b4c13a608b30f1582ecc2e660a2b0b399308c11a21f512d6d82da490c67a250b91940fc117209a8a81fc77643e91603f8f9687a8cc7be0903068182c0c2e060a630b318798c106e1dff3117835742c1a569f34ad58f7e3e5a1ea3302f82cf42e7a08bd04b18358c13ae15ff0556826b41746622f06ae859d4ad3e160d3e6f98b7c9ebe316d2535824fc93b617330f66883042da6765305398828c2b5d62df8b05998a41a157cdfbdaf93d7c2c161e0b068582d4c3ea616d306a9822cc19160c4b0b9983204984608653a3c823442c9a592aa7afc2254126a5a5eabafc7834418260f336135ed7ec8be5a5f046a824d4d7062baf05b485afc3c1a6c27063d829ec3d5615ab0bf58786c8cbe0c8106a98234c16a60cd30ed987ecc2f960ab32611823448c5e1f4905c19a4aa8cbf08653a3c9f17ab4bf093f24ed87b34418260f30596878342d7d7c5fbb288782c3ea60c8b0625859343ca9645f869985ccc16a616d306a98302c1a16320714075817e17a2669f0fb0823843c6209310aeb830dc2c020901311783574f33e0c0d0ba8834cc3e660b5304e9878ac2c56256128759218c3eca7f3b0b915e67e3e5a160d270985d4411aa0d330f99943ac16a609d30605878ac2c566624ab4fc5c34c15d669f8b6e82f443d467d6f0b98827e42bf2161f0f8f820c414621fa30631858349dde6c1f398f82194b13d789f8f2c9a112b13f609f05a9877cc15221ec30b5c5827e1a66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d70f6b8243c1a1e081f060f8317c14be0bbf0bdf85f9c2c1209090fd885fac3fd6081b060d8286c3d5615ab05d587eac18d6085b05fd87e1c2ef61f9b04c3af844a70e0d5d19c08577c2c42160d6020878fdad22f6910f71831f4bb360a02fb48c33f42f9a282ceb48d07e42c5d96918fff87c243c120d0906338299c3cce096704738339c15ce16e70ef382f9c3fce0817060b8285c2c2e08470fd885fac3fd6081b050d87aac2b560bab0635831ec17f61f870bbd8261d712208b52aecab8443dcdb89184d191ffc3dce162160208579c13ce1e0d0f66878b43c9a1ee3067e8a0b381230c470f848329bfe2308010fffbf4443d0209810f1082ec42f620c470b2385d1c178e0c270f938329c3d4e09a70ed387e9c10ce4f9d29f59236c12a6622f05b5835743d560d7b23ff8789c2c428610fe88c7ffd8a22084705238771c2e4e08a70b538569c2f4e0cd90b5a9ad3cae860d26e288c7ffdc4221f7f047f833fc15fe16ff0b6b8243c1a1e081f060f8317c14be0bbf0bdf85f9cc2368e115f08c2ad43e6a15df0f1fab8462c42c040e708c2d341a258e11db0885885ac21b611e308b58462bbe3d3114808baa4a70dc6118b6ea18462c1a1f2d60209936ce13661d104329172c16a60d5304598302c3c567dcaf108c268c3ffe8be10f4682e342f1a1f8d04268235c141e1e0f0bf785e7c10be0c7f053f879fc16fe177f05f38254c2d6a0cd93b20831ec14f61eab0ad5822ec3b760d7b04ddbff842c4209df0586b2f83ffc349eb65f08277c115a160d38c785b758082b4210b1f832fc14de4c690f579dae411a21f5104f08344410ea09f50f2188e9b97c333813cbb62f86100208ad0fffabb84194a09a50ad28215c14ae1ef7047782bbc3f3e095f06af85d7c19be0adf0b738254c2d6a0cd970f0ae785b3c20b0d0b4f6e786fe8a1d9eecf0f0104fbd599e184d187934102617b4e4f0c268c139a0c930f7a6c7862e0a16436e6064787fdc20a94f0f0c58842d3e0b0d0b4abfb861a760b3b0f5582eac2cf647c6d770c7ffdbec216f90ecb85e5c19ee16f7067787fbc3c3e091f058f8227c193e0ab10f588339cb43609530b5aa4b843c1a0beec970f938505c21621627087bbb05c3dce106ae8baa599c1dce1d67085b74d5f61eeed670dabed99c31eef0b06b01042bde16fd3714822bbc9c316754270b13865d526afac270c7bbc2c42f0e106ae858358082718f31b59effcd595f0e18b0182fec100e1eab0fd585fac3cf60b2d0f66b0104c8f1df618400822b43ffe8921044487a24131215890ec482c5c3e2e0af704fb8583c3e1e088f05478263c2b1e096d05b68259ce43609530b5abb5842c421df7058695d0c101dfd619594883042c0679c70f017b5879ac21e0d040773587f2c2080ec6b0c7bec13f61eab0ad5829ec8f8de561842d831ec2c321ea12c637e5861346179536139beac18f60a7b0b3d879ec12f61eab0ad582eac3f560c6b0b2d85cec117615fb0543835ac18b60cdb0f1d827ec170e1edb04758201c14760b954d508357560c20b69423082ddc2cb294610501831f43dc6d4610b0c87a846d8e08a51f2d85d0c3e4617c3057c8d42c3db21fb305a982bcc3be60ad95f607518614320960ca30c79f43d0a1dc92ce38d42b08c309a35430877f415fa1e19044287b8b50c309a3050182e6418fa2c12d830c25dc3cb28ba13c3c8280cdfd209e30f26826f4d972bba10bfba5e8416ee33e505cc87ddc178a0a38cbd0c7a8c64cef9a10fd9835f416a65472ddd0c7b34c48a1fd50f72898d48d8e0b60c5d0c268c3cfa1dfd58d09e264e3724c2342d0833f4c48a1ee304a6832141a2616430fbb8e30c3f660c7305a98334c3c561ff32431a2b030b4317f77cd0cc99c3d0a1dc90fd982d4c11e609990fd09be8c12c1b1a18f518268c16ee0afd0f718278c64ce1fb30639829cc16a60cd30b69822cc3c561ff305159308c2ec60d8506619218c3c4615c5054182015b9819aa184d18780c2c0609bd0f3eb7c85f1420b77057e87b8c3c260813063e825dc3cb2c4a10fbb830142f1233e53c6d8252c16960b530669835cc12e63ee4e250c28e4178a1d98fc50c268c2f2a17190b2ca4284dd426cb90b3e825dc3ec6638f4990642872e4278db1a8587ecc16a61e730479b1483be4309a338c7aec8418fa1ee3057e82ddca97278db4b90c352c16961f530669833cc12e6c520dd90c268c2f2a6ea1365c859f412ee1f630f2ca0c842e329321affb857f43eee657b312260c8690f278db0bae8252c16964ea305a98334c1122171106b9825ccfaf653a30f3485ba38a4309a305b4831f42cd21ee3057ea1f0416eda9218f019da9c2c058921840087ffd50421761067085c5c172e0c57066b8775c17ae1fd7051b858dc14ce09530b5a83364c45e65457d10858843cae47ff4310e70842eadfa21845685d5cdf569c2119c08795d80820d570f6682cb418f61e7b0f5587eac150e43bf0403829b4183a7644ce10c35ec2ef61eab05d5831ec3d0e60cada10dc63ce22e7eff0fa89570cc3a20b53046087ecc2b5209a90f629cdfb50431fff79208319c3cce08e705738779c3fce0817060b8285c2c2e09534be0858843dce08b50586a0804fe5e33812f3b8579b2f8392c106aeacb05b782d2c0c3e0c59643d0a1dc9054c76f06116a64cf3f97831642f8a0a250f12835642eb2176705b39e36c19ba094b06a582d2c2e960b530fa98334c2da60d330fd985fcc2f96082b05f982acc1a5616f326119218c2bce6c27063d829ec3d5615ab05ad82b6c150e0cdb456087d9c15b29ec10511afb063d0a1dc9055c67b06115a09a30fa8823441a2209e15d608248c2e8648870b218790c3dc621a95ca06eb0615060b83277d82ef4120a0b8921fb62b063d460c0572a06cb06161ad2c1bbe987b9b2583eb41243396445398208b52aecb01043dcddcc18f268344b39837f2f5c6087b9d8082160d74a0831641ab217590bb382d9cf132597906009546b7183081523ff831641ab217590bb382d9ced72789938dc9308c3d0a) (ReplayFast.packedGroup 6 0x1f4b0f4887cc490c683710502829356a131e8349e887f8b2a1309a3508482c4c3ec6082d37a4bc42464ce5c470ede87ecc177a0b5366047c4262c5e26fb04de821f44d8e2126d084c7a8c1346edf10b55826ac3b56086b0f55856ac17560c6b04b582dac3dd6085b067d8361c3cb61e87047d87b443dc609e104f1b2fc42eca1fc96a04b302416a61fb31a858e30c2b5209af0b1787b14168a32534204a80245299cc098f518252c3c56c4090bb1750263e5a0cad0fd28c1342e29c409cfb887cb308131eb30fd9820ac135215a90f1182e242d8a08c5054182c641a261f2106268f05340130bd10f96822b43c560d2b059582d4c19a609d30f5987ecc169616b304d4856a43e621661052485b14118a1f210636859c4113a0c4d2be372fc6115a331771388a7ec19022cd90ae487724135e08590f3e823f415da16ed1ab97b7c63d46d2f105a987ecc3de6160b0465820ac6a16cef11b93832042ea608d30f69b89c43ea60cd304e98568c3f261e830619824cc17e61e4b069587d2c159a1e23043087a44460a16c3117273bc610020865062487e042e2a1da904d4825943d8a08c50ae4b12c43b821e83053587aac12d60b6b0f75b95c43da1d2f1840082f443d4609a306a9878cc11661df304a5878ac3e62486358788568c13c60a4d0f7182a1c3d561eeb0f68827843f020b4106408219411422cd9143d820a42b7a314cd878c20043d46176306c2b3dc43da215eb05d587dac68daef70cfb8cfaa47fc9ef71864085f855ce1cf718400827843f020b41064087a4411428a70d3b8c2004134617eb040d8286c3d560bab0635825ac16d61eeb0ed585dec130eb8710f718278dcae22494c1b8c7a8c1aa61753046987b4c16a61f5306698274c10560bf3069587d2d88e1e571840082f4413c21f8105a08cc5c16d2ae711f73aa8c5e0e20d530ba987b4c2fa20d850bc982d4c3ea609d30415824cc17e61f4b0f48887335ce30bd10f51b89c419020865693882d4c3c661df304a5878adf1621763243185f4411420d850f48a29c655a621cd16088774ba4e315d310d995e9bc4e30bd10f518354c2ea608d30f69b24c416a61f5306698274c2fa2082b049982fcc1a561f4b0f48b11c62ec6486306c28873370e30b131a9287b4413c2331778388adac4df5f0718f518fb9c1aa608d305a98334c3de6082b069585d8c90c68430cfd8e0ec43b8ac7b167d8c7ec51f6317eb040dadec63d560bab0f75876ad4f6335250ae871ec7c7621d9104d1857443dd609eb0af587aac2b560bab0543835ac3ed662e10f7178ec666d61eab048d895ab076316795958822942d0ab5b10f5587bac7b95cdb1840d82eac3b563524dad8c268c2d5617eb05cd82a1c3f620cf10f22877c4148a1ee30ae8826bc1ad209eb0af5859643b9215ab05d5835ac18b61f6b0b3087c84100233170fc0831f416821e1905c487aa43f660873325c82d4c3ea6080d06a9878cc11660af30ef98774c3d223ee71b719d84b656317db041d87aac175617eb0af58934b056308710b3c8ba8c2dbac6d105e2830942ef2166f055f82845aba2162f0f50a40c51061c4b18f1187ce417b1f8b18f9687a8c116615b304a5878ac19563501243182615ba62eb310624826a43b52ab31041485b14118a0c2b06368c1343ea609830b8a827cc19960bd90bf685ce43e7215bd0bb18233411261ed50af87acc65b4e0c80d598c7cb413521da904148231418da098318828788c2d961f390b69857cc17b1dd318f9687a8c10e60a730b3987d4c2da609d30665828ac161617150bb282d9419020c6d06248260c2fda2f150f11724c63e5a0d530ba98234c3da60b530fa98334c13a61fb30b058232c10560bf30559834ac3e963501243182615b4621fa52b17831b4135216c30f11857641571da318f9685c54620a39a2d518c7cb43d463ee70510824541aa608d305a98334c3fa60a330f798212c10560d2b0b5087f8490c684310bb1956042c9a67a7066187bb414922644c218c7a0c2c0a1e230bec87f642d861f3905548b893106331e77818cfb9c1aa657a93428640c63e5a1ea351e88fb9c1442091506a985d4c11a61ed305a987d4c19a609d3041582fcc15660d2b0fa58d40490c609855ae8bd7443da208f1068883134439a342d0bb18778d27a315bd1d698788b47a329a30b5582a1dbba2087d12d3777461346f5d1047882d343dc60b13137d7d7465ac61e1adae8cb92c2bd5d5d185e887964180a178967688e30caaf269b924fd9b83c3f6608730639829cc3d0a3501243182d4c3ea60cd30b6987e843be60b730ff9828ad6ca20af1456073b467dce0a2106a982d4c14661fb30f7987f8508a1c6d1e6688e07c160a0c110f75827ac2bd6232b0f55856ac17560b9b05ad82a1c11360cdb04fd82e1c3ed6083b045282afde6a2324f39bd73346115a166f486887c143ee209710ee887bac13d61eab0ad582e6c150e09bb04fda75450ca20abf37509b2e43c3a0a74c868efd453aa20a87055f87aac14222b2adfa8cfb9c14420d5305a9828cc3f661ef3055f87f84142284510ee8858bc3dd615eb0f508daac3d560bab05cd8f29c75d5cb5185b587bac55ddf35184d1abe443dc616450622835a42db2586f0b1c830e43c8616c8cea8c2f442cde29671d6682afc14221dd10af582eac107608a50b428bbac2c5e1e5906028e30caaf21fb30439831cc14e669b924fd82d4c3ea60cd30b698d40490c61df304a582dcc3fe60a2b0fd08571415e2b6518f518be6c439a0ca10bb182ef472d986519f73828843f820d530ba982b4c16a61f530b69828cc3f661ef305f985bcc157e1fe1050887744465609eb0af5856ac17560b87041dba1442cde84510b1787a843e0a3aeb1b55611463cb2178931bd87aa413063778f428c268c3db20b05056c822955f221ee30b22826bc1ad216592c37afb043b9216c30b179f5ec3d51af918b21b38439f231679175189f348df63a0cebc8c22b413461fff0428829e5fe221f250fe285894164ac0914b4887dfc11fe0cff057f85bfc114e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93573b4603a746d21e354bb495763bed3d79138ec67da63ffe09ff047fbdda4102d8f69a2be9c303eed31f090b5aa8da3aed30c8514ea65da6d80ee769a3bab2da48afa094b05a593a8c16a60cd3069982acde6d1cb69a74583004c3d5f369b37182f4366d30b79556487d9b26d31f7f0b5a87f9b46d31f2d0fffa65a4175a0b3d0f538775c3e1e1e1f04af831fc3dfe15ff0fbf87f9c19b209536cb4ae5a416f289c8dcb4d492c2d7dd969ebc887d3b32d3be690b928a404150e1eab05b5b85a362d31fff0bff8254c2dfde169c0b48254c5091c169ebc885d3b02d31fff06b08305b7cd31fff5b3485ffc13fe0cff060ba1d243eb2b6c8db34f49a5af220b4f04278325c198e08cf05278e2442e9e16cf0b3b82b3c2c1a6c0734099f564b4b5d269846c8208c2c1aaca905bcbb1a414be0cdf0fd7aab24fbd5ec698f9687a8d4552e06904818340c16061703051b8263c16fe1dff057f8285c16de66c324e1bdb242e7e0935483485f04c0c676dcc834d848cd2b5e0698400bcea42d021e810bd88311c194e09a7043382a0491b615c705b5833ad55924c070f55831ac6f5a093b055d876ec1af615fb05438301cc9b64f4b5cd47cea787521e0f0bdf829fc2efe89c905f370ea7fd521f7755649301c6f5a64db5cd4915f412960b4b2c8993a8c16a60cd3064085c441a660ab33a3c88f0373537117384d9888c190252cb045985accfdfe0be105a98274ccc764d8d041582cadf601fea9c75485bfc2c2e1dbf0bb7aab25d9521f3ec754e1aa414ce17e7040b87d9d55924c071bd69c0eb0d539aa9047f87b5cf0824f06cd54f4aa417ae175704cb8783555924bab06ab74aa713921ebf0f06932bb45530c1f044f8339c2f5eaac905f7857bdd9531e0d3f756b2a61346f8a905fc85fe42f8e17970b7b82bbc123e0c9f1e148339bf153d0a905338259c2dce0be70bf38205c2c2e0c4774649013ba1530801045685e55ec5209a50ad282e94144e0a57042f8297c1abe0cdf056f879b41ada1d9f7894835748afa094b05a587d2c16a60cd304e9834cc15661ed326118deb411a209e12fc39f7acf68a1faf046a9b09cdf56cb8946b0aa7249a2e0c7b053d825ec3f6a1e030b3e87aac2b560c6b04a6834142fd615fb0543835ac14761fb16fa482293e2537deb3da29b09cdf56cb89063d87aac2fd61dbb5de48deb416c227e917d085d0c48ca1ef4fb14c2004115ab829041ead0a524521e8904c487c5c3c1e0d0f04478563c101e1e0d3613859ec1756159b0bd4648a74452177f23b0688a7b8521ed705eb858dd0c4239e0ee14c22b41346f4290f818220c1906f5c8fa14d8d0cf081b429840087a042f620ca704d38219c73c29c2105936e0a61002ffc90f408269c10ce48db05b587dac19d61eab05d5831ac1af6159b0603902ebff938fc9056b8783c2f7e0a7f0bbf9e62cec818fc98400af725b7920d8105eb828dcd80e755b2a358355d7793709b274576f2747920d0f044799e743d36159b040787aac17560a870b3d9832b479308ad04d1881f4157a2eb0dee4c22b413461f0304418320c2c6e166d7ae4c5bfc3b7e2ac10f0699abc935e5904e2e4cdeb41aa61ed305a98274c10561f4b31216a72617f6f3890403627271d92eec906b082dac11d61eab0fd582a1c3cf660cb0b5f830fd5592086ef764c31fc2c7eaac9053763b274892f6c9bc209d56b6d931fff0ed387f5c163e1e7f060b8c77ddd11fac98fb88229375931fff05bcaab241addeac9851e905035593160d3eac915f412960b4b0fa582d4c19a609d3069982acc3da637ad311177327e0622d14ce64c5734a685ecc984568268d49920883064199abc2c2dd4c98b67a5327af22de494bc4693263ffe6faf04b385b9c182ec0c91c3fba32618f6167b0f3d87aac17561fab06bd8566c100ea0c99cf0902eb81930d676bc8b1d23fe93080d0b6e98223be9309a30bca8db1c148a1ee304b0857f43b420c7d050165d263ffe0ccf43a4b1d2754929788c3a4c7ffdaf220ccedda4c2034c111db498f51878ac19565e24d5a4db09c3b3dcb49863d829ec2cf61e7b0f55856ac17561fab0edd82a1c13760b3b0b7d8201d9a9216950b4f73526102a0d3d0b018780c13461d9f4cf0b27843dc5c549d4a487bac2bd61eab05d582a1c2cf67674d4a4cccc43ba21e7b0f3887eac11d60b60c8a4c2f44116615b33ac0705263b3e094d37d5828443f69de4984d187ffd54920ae30b718219c2c6e17ff0b0b8254c3e1a1dbf104a8d914165a1679237d8ab04488a2530d524c7ffd44920bb10bd88311c3b4e48db04a99132b44931fff6e248a40412a63d31060b771263ffee449622485e5c163e0ce70f868e234551a08790bd77912617cea4499b229d90388931fff5fc48299c182e15e70546aa123d093179530ba6a126b31e0c7b0b3d87aac175617eb0af5859e4ee1e0c2518ea91bebff13389504e86fe263ffe1f0d57c49ce9c3fadaf89dbc48c1243b722895237d6de26711a16791f4665e263ffe1fb70edb822dc18ee0947048b8599c2d6a6a592ba1826db97130b6b0475bce263d561fab0f3d91f1b271317090f848599b47131fff56c487edc18ee16b70b338254c116a7f7ed6c4c7ffd43120c170b0b87b9c12a608b50b4691ffc1af6177b0f5582eac2cf21eeb063d8206c2e5a0b2d48c491bec11623f94c8c4cccc4488a15d0d0c4c7ffcd482ae890bff85f7c2d1a30b17744cd9158401ae8984a989b25ad121db911ca91bebad1336450b96894c4558239791b0687ec3f5131fff0fbf833fc15fe16ff04538329c2dae1ed704878207c183e0c5f052f82efc2f7e17e705db82c2571120d25148082a1c130e1eab063582dac3dd60a1b1751877442ba22af71d7c6e2279f221e35055a87cd42bbe1e3f415885b745d469fb10edc82f14184a1779067c859bd10620abf0406b9c23de131fb305a98354c12961e2b66049218c3f4add30f384c2f443e5aa7710fd8833c43b2295091f7387f041aa61753046987b4c16a61f5306698274c1056172b049982acc1a56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b9d95c887dc3c068ab90f5587a6c18f6443b0bbd82eac3d0e9b38c55cc2a1dd1929b38d95cc22b414da9f390f55835ec2bf60a876e5cba3258971dcb9840087fec180e0bab0635857ac2b360ceb063487e043d8235490ae8712e6134617950f018580cc766a921221d87ef4775a15fd05468266c2b361e9304c9856ac17560d2d043d820edf592174ccf9cc22b43d360bfb0534824743c05f7398b55876ac10d61eab05d5831ac18f60bfb0f43823ec73c29b398f86aa483d673f9390b336ace63b721f795b348599be67308ad04d187ffd1c720883064182b8c2dc617a7061b858dc3d1e1f1f046f835fc2bfe166d0bffae4e54a720b0d041f694e6102af9390f86831dbf27308516bcc6e4e7a5b20c77549c82055af31a939841f878f4558236450b96b84e4cd5e1fb0f09cc5e542ee2094d05b085dac3ed615ab05d5878ec16761e650aca638e76d92697b76ac87b7c2c4e15f70b778595c3fbe0a9f0f2b8277c3dde1df71764b80e42d6d8a39857f85bfc114e16d70f6b8243c1a1e081f060f8317c177e17bf0bf38bb25c0720bb6e61cca40562d20a870f5582dac50921fff04a982ffc2b4e17d70feb8323c151e0d1f058f82d7c2cfe1e7f060b8bb243f6ee0398f3ca2863407308010fff87fd5e9b2e2d95bec85e043e8e0a8f0ac78259c12a692d8dbecc7ffd87b217ff0ed387f5c163e175f0f3f8305d6d922ec9148087edc150e1e870b0687aac17560d3b0ed585dedd3d1c3d98400822b412a6c9d904d285694144e0a5705778217c15be16e772ecbd0642d3de5d9e2ec85834156dc5d98fbcb1525d992b9d98fd885fac3d560c7b3d638767b93b38ed905d885ec4188e0867246d82dac11d60ceb0f5587eac18d60d7b0543879ec180e39e1549063b67b5b20a67067382f9c2c2e697b0f73858342cce1f7974649663bb5b308ad04d1a4b6411060c83057185b8c2c6ea780e96cc7de5ad1192d9f6acbf563c5b316ff065387b5c1a1e0c1f052f85efc2fce2ec905db8c2c42c1a9ae8fa6ceed65c9b2c1694a6cfea242e9de4d9c46c8254dd1b20a27052b82bbc10bed0d90b737a36729920d670663b1d6311b31fff0bff85d7d2e91d0d98400822b58eb209a50ad282e9415be1e6d06b68293daf220ab760a4aad2418f61eab0bf587ec5d992a759867cb2d238eb394c90b67bb56526b1bb598fff87d1c3e2e16f70f078343c151e158f04b38254ddd119359ca6482d3c109e164f064b9ac8bfab3697b6374b9ba43caeee88f6acc2055aab216f905cb85fbca24eee88eaace156418ae0cef0bcfb5ba42b3d8559eb2c85d84162e1d97046bad965ed92f1590f0682d5be2b33d411cf094ded9cb20bc505abab964f0f652593f82831ec3d5628a9252c6b96611626f86e72cdab74f3166d27103e6d96729920896eb2cc2004115ab459044487a2413120b470f8b85bdc2c1e1e0f0f87b496394b309a3063e828646f821ee2e92cf31642ceed791562c824db84b309a30bca8584c2cf9bc598682878641872161172b06b1663e1aee88e62cfd1643ef27940fa2cf5e64126db459d82c8291c3b8e1727782c8d5c416f2784129bd883043c06160304de879f4a4b2513af82ce5324118db059cbcca53243e9e0a7706a782d3c109e0c9777cc6fe66711a2a8d063c85e3bdf33b79947cc876e4a8f18f998f86bde678a923a0cdbcce5e25af331e795b3465e663e5a0ca952cc83224151216890b8b833dc141e784129bd879dc1ac20b6b06758c5c43d560c6b05bc835ec150e0c070bbb8780c2c060c0504de879f4775a0d77052c87a1415d23a61054c69667a3321ff56ccc8cdd42c1a0916ecccc5835e3321f7917149e62cec823b70f8ccc22dc3b6eee88e8ccffa65ad3217970ff78b8a5293208b6ff4cc7a3415ae0c7f3b209e62c10461db90fbc82de5d8d21db6eb4cc2f443d46b4990ac68763419ae1fbf04bf9c18c5d921e797b64828fc126a784129bdb1724fa06829905a0879f4c8f58299a3ba9f40c2eca09d50b4587a2c16a61f530b058352d1ed1b499dd8c9e105c93194998f3ca8da3c933537b1ab882de4eab6080104d18358416d6176b0fb5833ad97121eab0ad582eac18d61e0d0b5582aec3b760d7b0afd82a1c1136159b0603826d42c063bad388887e0460da1ec12f3a857042bfa1e930bfa6ec6610020ce105708775dfa3209170fbc883042da21eeb0ef587aac3f560d7b0ecda8323fa3308510f3ca65a3ba3308ad0fffb14642eda09a704ff823fc102e09530b5a9a5ed3ed20bdee28cc20043ffed119450c82e043dae1fd705338254c2d6a697b79748795ba23308010fff87a041302172105d885ec4188e0ca70ed3b02449f3a095304b082dac11d60ceb0f5587eac18d60d7b0543879ec180e39e1549082c35eed21e26e50cc22d43dcd8a198400822b43ffeb41904d28569415de085f052f85d7c2dce16b50f848254d1832dce90b4f63066161af4198f1ea478368331fff4c0c8343c151e09670b5a87c2412a6697b51b4877db30331fff76f482055e5d21f7f067f8307c2f7e17e74df4abfa57cd253870b048242473c29fe98fd88bb1c2ef5afe98f9a878fcfab24c0722be8deb412960b4b275182d4c19a61711069982acc4f2d9be9869287c945202a369054387cd410061eab0f1f87a6d55927d592603829a42cde457d1bd6a0ba3dbd391e90f928a404150e1e870f5582eac16d60d3b0ed585dedd3d209530bf38577c156a0d60f4f4c7ffc19fe0c170bef9a904161aeac935dd647a63ffe9ae96374b7ba4182e1f093520adb23bdd3e6e9677487b9c116a697ae774c7c24d482697b0b6fb5ba61ac21e0d65c479ba617cedae904ef71ba63ffe0b1f067387bbdb5d36a4134bd66ba63ffe0cff0bf38577c156a5006f974c7ffdb9d21eff060b87c2501d1a2e98496b0ba63c8a3b98c174d3a8c1192089135c1773a612a6f76905338259c19ce16e705f387f9c2c2ea4e97274f5e441acda4e9846ca03a4a09e17eb040d8286c3d560bab063582fec2ef609871cf09b01d81d255d912648279b81d3) (ReplayFast.packedGroup 6 0x26cf0bf587aac3f021e9b0f60831a42f520d5d050e94723f78b09a30f75857ac3d560bab0bf582a1c2cf61fb10ae6824b43c9a1ee30f2296523878b094d0508877443dd609eb0af5877ac3d5615ab05d587eac2d560a6b0eed835ec150e1e1b041d859ec3b36092d04e68268c3dc60c8504788d49466a2a1c541428e54418d1a1c599e8878a472a181c584d187ffc199e167967a287bac13d615eb0f55856ac175616ab053585fac12360a870f0d827ec170e083b0b3d9ef6cabb26a410b6eabd1410e2094d0508824b4139a1ee31b558278c190a0d2f047887964f13e1f2105308d494114a33510b4282d04d70ad8c506b7b3b45318a5fa6ec62dcded63c198c58f519a6e4f13249fb2d5889484190217630fd987e8410ca0d7d05a98b60411e6096504cc857243b81af45e9a287ec39e8bd74553d863d163c6a55d97fa49a903ae8b16ab04d5876ac3d5615ab05d5858ec3d760c7b068d8206c3d0e8201065ab4d15b70a1fb0e9a2c268c2b9a1d910496b0ba43fe183458ee88574414223af8eea2c7ffc18ce1e67047382b9c3bce0c17050b8211da28abe456f428236473c2ea050bbd823ec2ffa1ffd05d5831acda22081b0435a7213a28b16677274879e411b2dd197502858359431be4584d1b7a1411b2ea05059a822d5088a1eeb04f5857ac3bd61eab0ad582eac3f5616ab0bf58246c1af615fb0543835ac3c3609fb041d859ec3ff61d9b0634829a4d5228c4504a682844125acc456bb4823c3988b17950ad063116115a1fb133d89c1c4125a0aed612c82974180584458400a21142ba29c850bf587e043d561ec12d5d621162d5609ab0ed585eac10d61eab0ad582eac3f560c6b04b587a6c10b608db04ed85f6c2c761ebb063d82fec3f0e081b0bcd87a1c3eb608fb61c2b6e16129a0a11049682744139a09a30bca87b8dcc0a08f50b328290c10e9c38584d185e543f6209a156c2879142fe28e04d6c2c268c114aa9854ac287b8c2b9a5448cac2c268c3ec62e9705428790c2c220ac904e8878e42b2216d8d4c2c22b4134608850f7182f35030a1d930601821f4103250dac0c2c22b42efa62896b0277a17590a17c5051285d656c0a094d0508b6a143d5616ab5d42827ac2b560d6b0f0db4a13750bff89040076a1612d6161b74247aa162d561dab0f5582eac3dd6081b126974a161422e848c942c33642d6aea04d142d4fac9f3aea04c142c22c4190a08a5391082513390b2d6704007b2169f3a0ca6d642c268c2bce890504a682845510a1dd10f75857ac3d560bab0543820ec2cf608a56bb4824b3510b1dc57d827221667da1f2cc442c76a413521ec56258742163d46094b0f15b302490c617636a0487e9414920cc35598876a41352db49061585b14118a1ed50fa9a452413e6173905ec7ec16100208ad04d185e543ba21eeb04f5857ac3d5615ab05d585aac14d60b9b06bd82a1c1ad61e1b044d8316c170e167b0478824b42b261ee31a9287e042b420c7d57c88344c14860aed0f6485f943c320d690acc87703120bb60550828f72b620b0c7d068982c6414861ec8d082c268c3dd615eb0f5582eac2fd60a870b3d87ec42b9aa2e8c702cee641259f6058f418bb936c0b764967d87581617fa0afd4a2079816185a08f50fda71816125a15b504fa7e8163ffe09ff047f85ad4102dea058fffb481413fe08ff040b8254cf2f5d205d00287c958122d4050b7f87b5c1a1e0c1f052f85efc2fcecf7929c38e9fc2c1209094ff4750163ffe1f090b84a4e2418ce1e67047382b9c2dce1de7060b8285c2c2e084772749a5ec3dce160d0f3cb73a3400ba0394e3cb3de52cf2eb795bbc8254db7f2b7f90b7b82bbd2992084edbfce9fe50ff20a5755fc85b9b4ff31f1755fc8259b0ff394c960648325d57f1dbf98f078217d29920b4ed5fcc2004115aff79627c85e04111209890ac482d1c162e0af704fb8583c3e1e098f0b3bbb565fcf2168d4afcbb324178a9cc8cafcf5de43b720bc5061285de43eee3b191c2a831ec14f6167b0f3d87aac2b560bab0fd58596c150e09bb04fd82e1c2bd60b3b04758201c16c21ea10bb8879c412ee1ed10f2c830142f120d11557c835743c06fd6104ca9b2e419ea0874d57cc268cc97248790f54877243f92082905bb82e6415fa1ee304f1a0dc419020c410420b93e415060d130407877f410ea0cf504ca793e648de24490fec713e6100208ad707c826942b4a0ba50f36835b561f21f0d60a4ae76361f31f0d7664a9d655691e0f9f6aca53257f32168d7f3c7fde71ef297896bc88293ddab26b237f3c73de782d28b78c7bcc59ddaf220936dbbceede41001d77984008214516f2967975bc8254d56f2bb798f408260529920cc6f5bcc7ffd26f1ab79e43c87b65e6f18b798687a5363e6f31fff4b3cb8de526f30a8f446c78de6100208ad70bc83294134a15a504138215c3dee08ef04af8337c149e20110b4fac5e41a0a80790fd885fac14361eab063582dac10b617db063d8261de4f20b60d8bcc5f3c3cb2167922e3785e7dab2de797f3c85a34a509fe798efba53242c9dde79db3c87aac2fd61fb162a485a343bee8f98db3cc216c11b6c678cb3cc22b411da0ced6a64719e7dab2ba794a649118b74f30801045687a242b121d890efb85a3578b1f2798400822b5b8f2ed59136482cb5ef32ca590f44856243c31dc798f86aad2338f31fff5fdc83294104e0a27042b8295c3dee08ef057787e7c10be0a5f0baf8337c15be16e704a9ab165ff71c879c03c87ec42fd61eab057587bac18f61f0d3d638852b00f31f0d62a47fee7c0720ab6dfdcc20043ffed5b90f4087884176217b106238591c2e8e0bc7061387c9c194e1ea70ed38219c91b6095305b587dac11d60ceb0f5582eac3f560c6b06bd82a1c2b361e7b06038e7843c06a92105868789c88761db90fbcad9a4128dd5b98fffb30e51472f33906338299c3cce096704738339c15ce1de705f387f9c182e0a170b0b8211cd2f61ee7559cbace5ee72e6b906ae8e7841af6177b746487aac17561eeb040d87c34bf1d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x290105438261c3d560c6b05b582bac3dd61e9b050d831a532aab15544aa665561002cf9554aacabdc7bce16d0c4aac7ec43b2237ded8aac5e559f2a0a69063482b2411922a970f55825ac16d62316cf2ac76ac17561e871480a39565d46a394fb2ac7ffc17fe15a70beb8323c1a3e0b5f0b3f833fcd482d2550f86a8153d4ab1fff43a489c552f118a558fff82a3d250a0966e92ac7ffd9f2aa395069285c9452020953750282a1c3d0e0bff0ad385f5c191e0a8f068f82c7c16be167f0f3f87bfc13fe0c170f5582eacd4821eeb0f4d876ad40aa0851136785745642a92250667681563ffe1fb77d8ab7da3ff2bcf950f9282c943e12ea05040ba3e539f2bce15052f63e563ffebb954d0a87c242e1241d906338799c11ce0ae7650a6ee5615fe16ff045385b5c121e081f062f82efc2fcecf794d7482c250e29a3958fffa2c543efe08ff067f82bfc2dfe08a7065385b5c3dae090f06878207c183e0c5f052f82efc2f7e17e7308db3de535d2ea050f9a878fdb62a8715494ab9a542d561dab043587aac17560c6b04b582dac3dd61e9b0bed8206c11f615d10fd88e7843be241f0f34af6a5413d615eb3548856ac17562696ed4ac5745652adc250f4d87aac2fd6226b0fd86ca5674fe296b0bbd64a57d92a3a7f0ffe85ff41af66d110f558774416d62af6f64af2d443d5616ab055d876ec2bf6a7b104f5857ac3bd615ab05d587eac13761f6b0ecd829a418d22af7404a826d4115a2a970b8e82c742cc21771053a602574f621deb0fd58766c14d20c696e1282004115a1f81154b857042c52091d0efa9c444da21871585dbbec563cf2160d6e8c76c563b721f7905bc82edd5592166ec58ac7ffd450aec254d0ab38556c2a1db90f12ba815f40a41d92aecb3455250a1e7f548a734563ffe0c670f338239c15ce1fe7060b8285c108e08b50f73ba4542cceb3696fb47a45610a2c764d48ac7ffd250a6a4105ff8569c2fae0c8f05478347c163e0b5f0f7fab8543f6e1f79690a8333b5c2bbac943a4738563ffe175f494285b9b6c2bc61504b38339c17ce08176512718563ffe9285054782c7c13fe8a24cd0ac7ffc2ffe92850b0b72856182e0a170423b4513642b0bb9690ac20542dba1fff5e0a835bc2ef29c1545126f0563ffecc1504df6705652020a875bd887a1b982bb815069285c945202ea05054387a1cabb21eab05d598805b991b81584d187ffd144a1e2505e283095d40a1e352aec85cd51e8adcc95c72a2b9416820b9147d28d42c71861daf25fca5794129a0c2d0f268a4543d560b6b0f75831ec2cc21ed10f908278507ca1ff10fd8b91043fd61ee30ad582c4c1776287b630282595a81183e584d18346c163615ab05d585a1c2f761ee3630282c4c12cad409143d657974dca09cd0ae6a67943f620a110f50a13943da199e584d185fac3fd6081b050d87aac2b560bab063582dac1b0e166b0f2d877ec2ef609870b3087b8d6dca1efd0bf282ca43b81b6e5845687e645e4e17e92be369b96125a0c7b0b3d87aac175617eb048d857ac3fe2670f0f6862b9779ca0cd10ec8a0b959b621fb14032a7194100182e58400825347741bce58400882c5a9caf4e5050887ec4de921f80fa72c90943d56f8e4ea72c20042b9a1fb105088ce25f1c984e5d020827abf1cb1eeb0f686e39617a23ee7051087f041aa61753046987b4c16a61f5306698274c14661ef3041585cac12660d2b0fa59218daeca83710f4885f459da2aa30ebb2c7cb43d0616056b32a10c38ecb1f2d0f5187ffc18ce1e6704b38239c19ce0ae70b738779c17ce1fe7040b8305c142e161704238254d944a1db90f1282f14184a1f7906bc85de5d40a71d90fb3878d4abb208b551c485b75b992bb490af3b7e941a220cd10ec882e458cca3ee705108354c3da6837105a98274c2b461f930f41858141466082b0b9587d2de0e2d6658f1187f842d860a4d134a719963e5ac2650fd9829cd1f4a0b530b6985d943f921df304a587b2c3c560a2b6a048821418d9c26584008d42c2ece94650616a719611ea3389045685e542c761ebb7302880d410e9946584568268dc88280650fd885fac3fd61eab0ad5831ec2d361e5b0fc3824b4710a1ee3057e821643b261e5d0f94601961002094d1554824b3bf4bb1a50438825341422fba50f6863e963f66ef0905a987e4c1aa6094b0f158320410cadd30fdd2c2004115a09a30bca87bac13d615eb0f55856ac175616ab06bd82a1c1ad61e1b05c3859ec11e2092d0fa6827343dc609e30fc08568416820b69063eaa8c41a26ef0905418290c15da089d6442876a4168a08c5684282d4dd449b1a585e887cb5214a3ee7051087f041aa61753046987b4c16a61f5306698274c3f661ef3041585cac12660ab3069587d2c90c68ca56952833c46b0a1e910f98824b506e20a050626ad423a54b09a30fd8b91042fd61eab0f75831ec3da2092d04f08e215e0e20b130f7163296134617950616827342b9a1fb10bf58286c3d560c6b04b587bac3e36085b06c38261c3da21ee304f0a11458c4990a584008268c2f2a85250fd885fac3fd6081b050d87aac2b560bab0635825ac3dd61f1b042d831ec17f60d8705dd876ac2ef609870f6887e041342c3250616827343dc609e35882bbc2471860b66e192c22b41346092d630283134710a15b50bf2be8943dc615f5057692fe41926087d058c82874180585258678857346b0a092d1c429bd24413e09a30f71820043f020b415092935243da1a12584f0a78942ece1dc91a858b36451759e25840082bf43fe20b1b0b8d82eac3f5617bb06adb18142b820858e312d2fe41342b104fd12cc99c180aef090fc9bd813d44b1ef30415a2213944b8c250af3628963ffe92850f3fa3094137d92258400822b5b84a0d5d28e4828747bce17a8ee12c20047bce0c68f612c7ffc3fae92850533630963ffedd45494282ffc2b4e17d706478347c16be167f0f7fb40943f6e87490f3c87d65ba32ea050b069a903a04b085140e287d645d926a4161e2baa14100208ad7de2a72142ba2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15a70beb8323c1a3e0b5f0f7fab8543f6daed5e26a8319c3cce08e705738285c108edd190b3369b563ffec4d5726aa0b5418ce1e67047382b9c3bce17e7060b8285c108eff95692a87c35a289a2d5efb487c352f1182d5e26ab935599aacf797fcaa4a15d4aad254e66af3e5589aaa4d5726aa13543e4a8f94f26afb0943dada4d5c52a8343b89ab9a150b7f613579f2af65549b4a4a14156a1f35057f8229c2dae090f040f8307c18be0bbf0bdf8577c3c7e87155baa87fd5472a0abf1480a3ec4150e255141a26dd561002cf954f2aab5541aba08031d3f87ff4107a17fd3688835ec2ef67c410f5582eac12d60b6b0f4d8216c1036179b0f4385ea53aaaa9550fd8675579f2a08b12b506b5571caa) (ReplayFast.packedGroup 2 0x7eea82c942e4a3891308da8e541952d7913fc787ffdfbaa0b250b928e244c236a3950654b5e45250a6fc8feeafa8143c6afa057642a9b543b7209250692a8e543feae5d5516ab3de3cbabc4d50fbca275415fe08a70b6b8243c103e0c5f05dfb7464176d89d58fff9576483b2aed53520a4a1417fe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 84, 96, 121, 132, 136, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 136 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h55, h65, h77, h84, h96, h121, h132, h136, h142, h155, h193, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R0.H2 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)

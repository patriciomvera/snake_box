import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,true),(59,true,false),(11,false,true),(13,true,false),(21,true,true),(12,true,true),(21,false,false),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,true,false),(59,true,false),(11,false,true),(13,true,false),(21,true,true),(12,true,true),(21,false,false),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087367299))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 1220629) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 1253401) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 119307817394313)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 154) (.fork (leaf 2080595987) (leaf 3959676955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063557) (leaf 125906229469349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 31338833158153)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 61026049810471)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751733905) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 134702859460787)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 1499191))) (.fork (leaf 65424767508503) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 94300641405253634983526424) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 17248559295) (leaf 12953526449))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 114912858300559)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 1744981))) (.fork (leaf 51132995625029) (.fork (leaf 64327135158341) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051105) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 1908841) (leaf 62129454243913)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 112434676557187077582389300))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315739) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227385)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4424089) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4489681) (.fork (leaf 4424153) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11677319179))) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13690830859) (leaf 13825064971))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 16643981323))) (.fork (leaf 9663832080) (.fork (leaf 9663963152) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 9664159760) (.fork (leaf 9664225296) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13690830867) (leaf 13825064979))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13825064995) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))) (.fork (leaf 95668786282536) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 11275034664) (leaf 11275231272))) (.fork (leaf 136350717116456) (.fork (leaf 11677425710) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 12080537652)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13690830907) (.fork (leaf 13825065019) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13825065027)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1925187) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326)))) (.fork (.fork (leaf 1925211) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 13087563907) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108312969388163)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 13745036271623) (.fork (leaf 22541666164743) (leaf 13745036271621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 42332338626565) (leaf 42334217674757))) (.fork (leaf 119691183188135269272494218) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))))) (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 9346855575561) (leaf 97316511015053))) (.fork (leaf 114908697059469) (.fork (leaf 97316511015049) (leaf 114910844559503)))) (.fork (.fork (leaf 97316510998665) (.fork (leaf 114910844559501) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 46730922074117) (leaf 46732801122309))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830433718279) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 6107160603))) (.fork (leaf 6107389979) (.fork (leaf 10537361547) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 52228882915351) (.fork (leaf 52231030431771) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 29139809902597) (leaf 55528357404677))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 31338833174565)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999399))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318121824421) (leaf 128154696997156145060937864)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 97318524477583) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446929) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 35737953443865))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 68723839311925) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 98531217785703672605851654) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992417901034094726) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107132035271) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827885064449117683724) (leaf 121510062301325))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 61029271330891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 140244250521373594172883088))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 64327672045651))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631495) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 119311307448473))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510330736797))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538517150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332689952801)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537184) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 57731139264581))) (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 57731273482311) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 149311710749391465442230446) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 64328208916533) (leaf 139104933028053)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 151125025727869210456785108))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 141303956300021) (.fork (leaf 136905775554793) (leaf 141303956283625))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 8523833459)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4292879) (leaf 4260113))) (.fork (leaf 4342033) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4260137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4292907)) (.fork (leaf 4309293) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4276537) (leaf 4260159))) (.fork (leaf 4292927) (.fork (leaf 4260161) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4309317) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4243787) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4309327)) (.fork (leaf 4342101) (.fork (leaf 4276567) (leaf 4309347)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4276583))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4473221)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4440475)) (.fork (leaf 4538779) (.fork (leaf 4522397) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4555177))) (.fork (leaf 4489649) (.fork (leaf 4456887) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424133) (.fork (leaf 4456903) (leaf 4538823)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4538825) (leaf 4489677))) (.fork (leaf 4506061) (.fork (leaf 4456911) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 4456953) (leaf 4424189))) (.fork (leaf 4489729) (.fork (leaf 9664815120) (leaf 1335435)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 1532043) (.fork (leaf 1597579) (leaf 13422362635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 1794187) (leaf 1925259)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16644137080) (leaf 9866182672))) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 12550537232) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 1335443) (leaf 11275493416))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1532051) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 1794195) (.fork (leaf 1925267) (leaf 1990803))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 1794211) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990819) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 16308830248) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 15772057652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 12214558774) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1925307)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 13826023502)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925315)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 1925339) (leaf 1990875))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38253281302) (leaf 38387613732)) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39864483934))) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))) (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623)))) (.fork (.fork (leaf 5145195) (.fork (leaf 5210739) (leaf 5227125))) (.fork (leaf 5292603) (.fork (leaf 5292669) (leaf 5309055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5374599) (leaf 44162933309)) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 44834103871)))) (.fork (.fork (leaf 5472915) (.fork (leaf 44968337983) (leaf 5489301))) (.fork (leaf 5554845) (.fork (leaf 45639508545) (leaf 5571231))))) (.fork (.fork (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 46981849669))) (.fork (leaf 5735091) (.fork (leaf 5817021) (leaf 47787254343)))) (.fork (.fork (leaf 5898951) (.fork (leaf 48458424905) (leaf 5915337))) (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 6062811)))))) (.fork (.fork (.fork (.fork (leaf 6079197) (.fork (leaf 6144741) (leaf 6161127))) (.fork (leaf 6226671) (.fork (leaf 6243057) (leaf 6308601)))) (.fork (.fork (leaf 51814277715) (.fork (leaf 6324987) (leaf 51948511827))) (.fork (leaf 6390531) (.fork (leaf 6406917) (leaf 6423303))))) (.fork (.fork (.fork (leaf 6472461) (.fork (leaf 6488847) (leaf 53290852951))) (.fork (leaf 6505233) (.fork (leaf 53827789401) (leaf 6570777)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scStep1C 4 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scIncC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 2 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 18 2 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scIncC 19 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xca404a504520052c3e481e4a072586c902c9406483a4b06920292864970492009287890389606241a250512c0448384a0c25021204128009787f103f140f88378b05e201e2877160dc405c50ce204e2c03883d8a0ec5c0d88358a0ac402c5873103314098b0462006287d141e880e8a1b45f05a201a28751035160544194504a2c02883c8a0e440645869102914048b8711031140888108b00220fc283e1607841b8505c280e1076141b0bc0b08330a0984018587a103a140d0b0d42054280a1072160c8404850442e00841f0507820382c3608160a03058741034140a0a190409050082fc3c081c0a06041a05828100814380b060202028201000161ff80ff903fce1bf80bf901fc0efcc1bf00bf219f9827e007e43df20ef806f90d7cf057c017c873e033e604f818f9047cc01f03ef20f78077986de02de406f3875e035e40af032f304bc00bc879e60e7806790d3c829e009e438f3e0c780479043c003cc3f701f7207b986ee02ee407703b7306dc02dc866e704dc00dc87ae03ae606b81ab9055cc057039720cb9025c045c802e787ce03ce40e703673059c019c874e60d3805390c9c824e004e43c73838e018e434701473011c0e1c830e604380839001c87f603f640fb3f86f602f6407b03bb306ec02ec8676609d801d90f6c076cc0db035b20ad9c05b039b20cd804d98236003643eb307ac03ac86d6416b006b21d59e0d5805590cac04acc02b03cb20e5981960696414b004b30e2c062c81167042c002c87e603e6607981b9905ccc07303b320d9902cc0ccc82667c03303d320e98069986a602a6405330e4c064c81260226600981f19078ce07181b19058c018cc3a301a32051986460246402321e180e19030cf0d0c050c8086070660c180419040cc00303fd20fe903f40df482fa701f40ef4837a017a619e809e900f4c3dd01dd206e90d74057480ba7e1ce80ce902740c74c11d001d21f6983da01da436d016d301b40eb4835a702b40cb4825a005a61e680e690334c34d014d202690e340634811a7821a001a43f501f5303d40dd482ea603a81da906d402d4c3350135201a9c3d501d5206a81aa982aa00aa4395306540254822a401503e520f29f03940d9482ca00ca61d280d290294c3250125201281e29838a018a43453828a008a43850185302140414800a61fc80fc903e486f202f240793c3b901b9205c819c98272007243d930764036486b24159005921cc9c1990099208c800c987d203d240e930da405a480d243a901a920549fe1948094900a40f24c1c900c921a498292009243890189302240424801270fc407c481e206e260b8803890ec4c1b100b12198904c400c487a2783a201a243510151301440e44832260488088900440f84c1e100e121b09c161006121d080d09814206424121300840f04838240c1034120a09f01040e04830201026080800090ff8c1fe00fe21bf00bf180fc077c41be3817c067c413e003e30f78077881bc61af00af10178873c033c409e3c31e011e200f01f7183dc01dc436e305b801b8875c035c60570197104b8e01701e7107380338c34e014e20271871c031c408e2087000710fd8fc1f600f621bb00bb180ec076c41b6302d80cd8826c006c61eb00eb10358e1ab00ab101580e58c1960096208b1802c07cc41e6207301b310598f01980e98834c014c6193009310098c3c601c6206301a31828c008c43863830c010c4106000630fe807e881f461bd00bd101e88774037440ba3e19d009d100e80f68c1da00da21ad182b400b4439a019a302680468803470fa807a881d406d460b5003510ea8c1aa00aa2195104a800a88794783940194434a014a301280e288314604500851002887e403e440f2386e402e4407203b2306c802c886646099001910f4883a401a443523f82a400a443920192302480448802461f100f1103880d88c162006221d11c1a200a22191009118044078441c2303080d0882844042038220c11e0410081100080ff0c1fc00fc21be182f800f843bc01bc302f00cf08278700f00f7083b801b861ae00ae10170c39c019c204e10470007087d87c1ec00ec21b600b6180d8075841ac302b00cb08258005861e600e610330e1a600a6101300e30c18c008c20861801807e841f4207a01ba105d0f01d00ed083680168619a009a100d0c3d401d4206a10d50055080a870e50065081280228600a01f210790c0e4036420b2101900e9083487e0520192104900090c3c401c42062186880288404403843061002108208700100fe083f001f061bc00bc101e0c3b801b8205c10ce004e08070787b003b040d80358305600160873060cc004c104600060c3e801e820741c3680168203401d41835001504328304a000a0879041c800c821a41f05200120871003106044008410020c3f001f0207801b8182e000e043b038360016043300130300c00f4083a0606801a81054080a0072041903c0900110200801f0183c001c04360305800180874041a000a021901c120002021e000e01818006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf10578838c414e20f5f020e83af41b9a1e688d46c387c08021d0d05d0829841c9a0445027a83a4c261b0dd10542474361b0a0b85071883a4c15e20ad105424683614b2120d858283c141dc60dd08c06c13f4316a0b23079182a8c080609bb06dd83b2c1b9604ab058d8266c13560a9b0fba83fe4337219d48fbac3f6432ea0ea104dc85ae4096218108cbac100415fa19d50b1a8101414b212b5070f836e41d720e0306cf82764093e0ec5058283c14142a0ee30592810841ba112b5856282e141d260f048c5ac2bf4378a0ec50caa86754080a0bf90291858d42baa0e028f1ac60941b0916358500838a4152e099705cb8121c1b0e044702a383b1c084e0f870daa457561f460fde8ceac28041c520aa704d38369c090e0d8705c383c1c1f8e0f4706e386d5615820429051482c842f8919558500813f415fa0a590d1283d8c1dc60b5f0b92869941fb211e507018376413b20ac1024f83c1c2242048706f683b1c1ebe0429051483a241c121415020183f8c35f20f93070f825ec1d720ecb06cf8366c142a0fa48a0ac26ec1b760ecb06e58266c15360b25085c8285432e20e1e88f2c100409fa0b4306dc8100c1c3e09bb06dd83b2c1b9604ab058d826ac15360b0506c2842e41ba20e01025846996080204fd057e85a941c060b430201826ec1d9604ab058d82c141ba20e0104e0846622d4b0a01057e8376408860ac107fc842961e0e0487055345c9614020a9705cb8121c088e0ec707c3828a41e420ac08d12c3c1408a61c25878d850961b960d7a8c12c12c41cc209a106a645f16161213a08de2c28041d420f410cdc863141d8a14c48f62c38a41f8e046707d483f541c8914c58e5487612318b0a01071482bf40a8e0b4707a38121c1d0e0d8707e38129c138e042905148138414920bf907fc83ea408860f0905ec44e161d960d9a8ec2c13f413e20af10568843e4240a0bf9052c82c141e360dcb06bd8114c1f2615c107b182d7c08060ded07f183d7a3c0b0a97024383b1a340b0e87053344816140204fd057e83f6409c209b9023c810a41c3e0ec7024382a5c1c0605030b7cc100c35f3041307c982e1412f60ecb024d443e6080209bb06dd82eec1f760ecb06e583f2c1c560b1b04ed82a6c1db60a2b05a0876e41ebe09cd06f682d7c15ea19608edcc5ae425b20bf88cdcc2a9c2582048707e345ae61fb209b9085c8387a39730fd105af83b142b8110b985628144c170917398f1883b143071133989cc813f23a73040104dd83eec1d960e2b06ad828ac24730b4d04fa82d0228730a7107af460e608021cd9076082d0415960a2b0765838ac1ab6097b07dd82bb423d20f92896cc296416091cd98500843a40a8e0f4702438361c1e0e0a9704d382b0415da0401027e8466426320f9304bd82dec1d960fcb056583d6c1682139985a6835341bea199987868100a2333040104dd83eec1d960e2b058d8356c14560b4d05a085c660a420e21058244c6609fa0afd08f48356c1eb60ecb07e583aac09360b7b09e88114c1ec6040305a18104c1c060e1f0221826e417f111e98200813f4169a0d4d0b348270c16820df50201443a63e1219a88fb4c13f41bda0a7105af8387c16c604130201445a61bda14808f34c3b3417591669827e82b2c14560ecb07158356c12f60fbb06a683e4c08a609c307418100a33530401050e846243e92152904fa8442239530db105d8867241c3e0f5f024d8144c1d961d2984bd83e4a2a530b4d06ad82d6c1eb60ecb06e583f2c09360adb04dd83c6c1bb60b7b07c98114c339211c90578467261c62183088e4c2b4428620bf90a6483d7c399309cd0f704532609fa0fe30864c3d8c08051f49850083f641ec209b904f88387c38920b4d06ad83b2c1d56049b0e2847126080209f5027a82d0416be0acb06f683b2c1ebe097b028983e4a23130a01056083c1c1f0e0487022382a9c1e2e0b970a8447c2616da0f6d027683d7c29020b5e8a84c10042be2110985a082b2c14560ecb07158356c12f60fbb0804c3e4c3fe304fd05a6835341dea09c30201457c615fa0a7d08b8863c417f20443070182e8c1b4615708c78c2bf414fa0df90291869041c0604630ab8c3a741bb91971875c8367a22e3040507fc829641fb21b310578838c43f6209f505a647ec609fa0afd06ad83d6c1d960fcb024d826ec16f60d8507c98387c14e20db907af8380c1fc60503020146cc615a209f505a682d6c1b960f1b08f0478c608020b2308b082d041d8210508a18c296423c1183186d882ec41c3e0f5f02898111227a30a0102a383d1c3ea2048706c382b141e0e09a7070f82b0413720ff88868c14f412f91f5185008151c1e8e048706c383c1c134e0ac107fc826e41fb20e1f0e28c3614170a051302584414609fa0aed079182a8c080609bb06dd82eec1d960dcb07e582c6c1ab609db04d582a6c1db609f5072683834139a0f5f025887b84080a0ff9052c83f6423c20ad10ff0860461c3e0ac506c247f8614020a7104dc82bc4158205470cf0c121c1e0d11e1876282c123dc30a0105538269c090e0d87078383d1c15820bb104f882bc41bda0ad105af865860a7a0e2c88b0c13f415960a2b0765838ac1ab60fbb0b2082a8c08051fa187ec83ae41f4a0d9e89d0c3ea41bd20af08ad0c3a1c148e0aa088d0c39cc1fba043d06be46a8613860d4c8950c39cc09e60af306d4462861c520df104f8810c413620fa88990c27c4159a0f470c90c361c1fcd112187838261c090e0d8702a383b1c084e04290514838a41be209f10234837a41f5115c1827683b8c08a511c185768268c129916c187d18368c1c0512c18500838a4134e0da706c382e1c1e8e0dc70214828a416c20a490578811a41f511641879184a0234830afd078383e1c090e0447055382e5c080a0fa3070144e0614020f0705d38119c15820e05053c836c41c8912818576872061e1a0d4c8a40c28041c5209f106f882ec408e2130187e8810c42a030ac107d48261c1b0e04268b00c2f2c1f960f6a8900c100415960d6b05a0838fc1b51) (ReplayFast.packedGroup 6 0x1bbb0e834709e1c520f19054c83ea2204f0a0107148431c29020f19054c872ec1f520fc702138121c1b0e0a1704c3812b417ea0ac08863c28040a8e0b47024383a1c1e0e0e17056082fd41fa204ac8b23c3dac1b511a478cdd825ea248f0fe10e23c12341a9914478e2e83532308f045307c983d8c15c61b87827e839cc08260e130cc3c100c1de60bbb07e583fea350f0a1906d444a1e1ad60f6b057583b2c1f960e2b04bd82eec080e1d07827e839cc08a60f9307b182b8c340f040305f183bca380f04010f7d83b2c159612fb05a083d8c1fc2045304fc82dec1f96041a8f7dc10043cf604fc8d7dc2c4409e112fb8200813f4159609bb05a08100c1fc20b39054683be414360e2b026d835323cf70feb04bd827e409f2045307c983f841b860f63091d45eee12c211c08dddc13f40946175a8eddc372c1bb515bb8a8d826ea33770ecb06b5836a23d77095506b445aee09f20ba104fc44aee1f8a04048e5dc280426020e288c5dc10a41dc20ec702438391a36770a390d7c44cee12e6136b0539811cc1da61e3b825982fca2c77097b06f183e4a2477040305a0850ee1f760e2b0515440ee1b0e0ed709b545f6e15fa0f870ced8111c172e0e028cedc25cc1e0e09870c0d8121c1b0e04b304ab83b5c17e60ed3053945d6e1d4604028dadc38a408520a29072482c241f51115b8763810a23cb70e2904b983b2409120b09051283ea41bca0fe9072583aca37370ecb04bd44e6e17da1d9b8538827c22b37040104bd82dec1d960fcb05658106c16820bc1077c4626e14020dd904ec82b04093e0bb9050a8367a2a370ecb059d4646e270a045a888dc27641db20e03023c82b0224370e5b0229810ac1ef5181b87838261c090e0d8704ab83b5c26d604728af5c13f4093609bb020183d0c15860b848975c2bb432d51ceb823083d7229d70401027e826ec37ba04030b8c8557226d70973026583d2c17e5196b827e82b24301a10a307ec8462c16460f2305518100c1fbe09bb06dd82eec1f760ecb06e583f2c1c5604ab04f582c6c1ab60b3b04d582a6c17360fdb076d828ac30560ac5075a812d41c3e0b7d0fd083ae414ba046506cf460ae08021c4b070f826e41b720eb906cf86b2c14b20f05058283b8c36f91acb820082804080a1a4104d382b041b0e0ec107a382c5c1682048d07c487e343f420ad1050a82b6416091c4b82008361421720b8502588398413420e9307008393409ea130c88c5c3b1420a6188b06dc85f8c1c3e0ec109e94622e2da60ec109e98387c1d720d9f0b99865cc33e609bb06dd83b2c1b9604ab04f582c6c1ab6097b05cd857041ba20b05056c828542a2519f3827e82bf40806137305788151c1e8e048706c382a5c134e0e030aea8101226e70e310538841cc1ebd1973857e8140c1c060a97024382a9c1ace04570e998101220e70fe3028683e4c12f60d7b05bd83b2c1b960fcb056d82f6c1e360f5b07d6829341d9a0bcd07e682a122e670ad107e88530c39711d33857e82a4c0a060f6307018398c344a0d9705d981364170e049f04b3812241c4a0ea489e9c6be437ba1953076583d8c3da7097b022945b4e24a60e1f0d7c8478c090e05470e3182b4432a61b5387b18114c384a0a848aa9c372c1e351953827e8504c08060a9b06e5836ea24a70a0104dc82b0434820fde8829c280415fa0a590d1283d8c1dc611e50c818372c15360b9b05ad8504c1c3e09b9075c8367c2a260a15024f84c4e1db209d909514544e08020fa5023283e241cba1739052683f043cd91413827e86be421721d63020145f8e14020afd0291811e4080a10a505604478e140204fd057e83c1c152e0ac107018140c08060dbb0eb18372c153616b88eb1c100413760dbb07658372c1ab609ab054d878d238c70af106f8838c41b0a049b054d83b2c1b96097b06dd83e4c08a61f69028983d7a3547053d07be44a8e15821ca3870183e1c088e0b968851c51b41d8a18bd0afe83b2c15960adb05ed826ec3d060bf905538269c090e0d87078383f1c174e046707a382c5c1c0a1b43057882d143d8a0ad106f1810c41f2614c385af835ec1dc60dcb078d82a12368704010500838a415260a7d0718872a414e20fb1056083d7c1f520ec105e882d041be20b0d020e837343afa0ecd06f183eb23d0704fd052c868941ec60ee3020182d7c1686190306e5835ec1f260fe30a1c8580a32070401055583c6c2ef91603857e8378c1fc61d7d07af83fe41bda044304f88380c0a8e0487054b457f609560b1b04bd83e4c1bc612fc8d7ec3f541f5112fd82008570416be1d7d05fc829642efb0b050dbec74741c020dd08ebec28041c520973055383a9c090e0e87078383f1c174e0467026b8389c1c0a054505a283f541b6a04350e5483ea417e60ac105e882c24097a0d688c5ec387c26ba0ec10dee83b2c09560b1b04bd868341f2615c10e5c82fe40a260b5f04d383d7c1b0e0ded07a3837c237bb0401027e82b2c13760b410dae8100c1ec604530d1282dec17060fcb07ad829341f420b4c8daec3ce435f1135d8d0e8296428b9155d827e86be40826042307c98293416f61c5d87e583d6a28bb04010500813f415fa1a2507b183b8c223a0b050e8e83a841c020ac10b52837441f0e04ab022383b2c172e09bb070182d0c08051d1d820085ce413821e6c888ec13f41636176d078d4687608020a01027e82fe4154e09a702438361c1e0e0f47056083a8439521739057882b443cda0bc105828689416360f1b07b185db61d960dcb04dd835ec08060f9306e186be23cdb040105a083c4415960ecb0595451b608020a01027e82c8c1e460aa307fc8100c154e09a706d3826ec1b760bbb07dd8121c1b0e0b8707658372c1f960e2b078383f1c174e0f47058b8371c09560b1b06ad8276c16760a9b07ed83b6c14561f4d056083a842e720b4107e082f04138210cd07af83af416fa0eb5058244336135a1cc88fa6c10041d820b410246845341c3e0ac50d464453614020e290fc682c8417a20e0507e483ea41bd21ec48fc6c2a4c14fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fd06fd82fec1ff60ecb06e583f2c12f6053b05dd8114c1f260f63020188e861d863da184e183d725b430401027e825d416ea095c94d0c3b2c09560b1b06e882c125d430ae30c4b4da860a8e0f4702438361c1e0e0a9704d3860ba594304fd1590839ca49430e7304dd82eec1d960fcb059d83fec6e430b7d07be826f438ad2b219c9082e4c15c60b0307798100c15aa18569c90c13f41ce60e9307a18384c08060ef3078182cf41caa0b0a9910c2b8c2d6e0b9307a18100a68430ffb19c0490861ac61bb69c10c3da409d214ef07b84808615c604529fe0c25ec382e0f7a9be0c25ec1ef60ecb021582aec35cd23c19b6083df4206e0b3b025d83e4c1d960fcb04dd83d6c61812ec189d383df26d83234105be82cec09760abb076583f2c085609bb07ad83dec1f2630c18e23847a2418313390f8f835325e8304fd074182a0c16393b4182018ad0613860ec304ae48d0609fa0e7306de846fc348e0d4d05a68114c1f2609c307418282c5501264184b983d9c09ae1e3b06f248906274e19169e20c2d341d0604529a20c274c1ba61dee9c20c3d941f652841859d812ec15760ecb07e5810ac13760f5b07bd8402267030e7307be8699c16f92d8185088525a6b0304fd07398114c1f26183702718aa0417c609c3077986d7c30dd2a81827e839cc080612bf04dd8112c31ad248186c682ec42641288185b18138c340d20818200813f412f60b7b076583f2c159609bb020d83d6c337e0ef910008100c1672042305a082bd423812e018ac78114a6c030a3305254980608e209f09d00c13c413760ecb06d548806098a1a05056b4b00612e604d705eb863da70030e8d04f683d3260031abf06b54800612f60b7b076583f2c1596041b07ad865fa33ff0ef906e183e4a3dff0401027e825ec16f60ecb07e582b2c08360f5b0f7b83be408460b390adf8470232ff1ef7077c8100409fa0f5905c185eec1681147f84ae83574174a0b328fdfc3ab422ee0b468ddfc2d341a9a09610adfc1484168119bf8d7781002237f19bb06ad47afe1d960acb0ab346afe1d960fea895fc13f4330e0e728a5fc100409e20f710510857ba2e7f0a010890827c40a8e0f4702438361c1f8e09c70d1fc10a436b60b490560450fe080204fd04bd82dec1d960fcb04dd8106c08060d9904fc4477e09fa0e7304dd837ec1de6110f0d178296c13060fcb020d827e236bf0ecb06fd44d7e09aa0a648eafc28041c520a9704cb82e5c090e0d87022383b1c084e0f870514810a40a920f4909f783ea23b3f19cf05be4567e14920e7107f44467e08020d5b06a682d34091a09f505a08627e2c0212a0884fc6ebc13351f1f824682d022e3f0afd076382f1c090e0447054b8135c1eae136b023984cec15660e028a0fc100414ca0f89022e82d0413ea0e4c89f7c2c2415811def8a678380a2bdf0a6105a0467be1d960aca88f7c14f409ea1c2f07be46bbe1fc21cf68977c13d41c591cef821583eaa29df0401059d82aec1d96042b077583eac13d20b7106d085b9a22df0e9704cb83a1c1b0e0a6707d3851be1c0a05448c37c356c16760a4d021683df2375f0ecb06b584a823b5f0ee10560456be2d7604008cd7c14f409ea0b1c8f57c3b2c1ad516af87a482b02355f1577027e44abe1b2204910560452be0a7a18af827a83c72215f0b91054882b022e5f0a0107c883a4415811d2f873982f6c1bf60ef3050982ef408d91a2f888786eec24351c2f879d8573c1639182f850082bf41b8a040507fc836e4137211568ae7c372c147519cf859d8513c16b91ecf87e383ea22d9f0e6707b38289413c91ccf8f33838a2299f097307ab8275c36ed1f4f873983af43bce0b3b076582f6c1bf611f706d64793e1d7a0e0d0ef3825741676144f8765838ea309f0a15052a826d23f1f0e99097545e3e2d820afc8dc7c13d41efa1f5705964563e351e052c8cc7c12541e6d118f874a82ffa3d1f04890ad045a3e1b0e0f468d47c76ec1af5128f8739825ec1af60ecb06e5837ec1c0e0b0b077944c3e080204fd073a835d41459110f873983654172a09b48d07c2acc2fb5120f86e2853da381f0a010228826441581100f8739826ec17760ecb07e5825ec1ff60f9308fbc284c1de51ef78200827e409f20ba10e7bc3844168114f7875c83fe231ef0b4b05f9443de1d0e0b2707f445dde37760a1e8dbbc2fcc26d60f330239455de15460f230201445de1d0e0e168f3bc3f94276e0aa68d3bc25cc1ff20aa702438119c09ae04c5021a82fca376f0f53058544ede090e0f668edbc384c15aa04448cdbc3fb41be111b78d0b839ca3d6f1c2708b445ade09fa0d630a6b8114a396f0f7d05be826f4326d10b7850c8386424020ecb05958356c1e220e4c8c9bc695c14321f668f1bc3b2c1e7a0dfb0779448de350e0b7c8e1bc3b2c16761f668c1bc2d8c23ad103784bd83dec1d96042b06b582aec350e0f7c8cebc13d4149911d785518114a3daf0eb50d4383e4c37360d6a8e6bc3684168114d7878182c2a31af0ecb059d82df23eaf1dbb079d45d5e090e0d8705538261c132e040508abc2b041bb20e028b2bc2a5c1c051a57873983cf42bcd1c57859e83bca28af0a0b07794615e09860a4a882bc100409fa0f2305518100c13760fbb0765838ac1b560a2b05b883dc41382149785f082d02312f0e5507824425e0a9204288f8bc13f41ce60f93022983f8c142618e68c8bc39cc1efa0b7d059e8685e1b7a09bd0af34705e1d96042b055d83df4167a176705be46f9e17ce19e105604779e1d7a0b7c8af3c36a41de611e78575838ac080d16e784e082d0235cf0d6b0973c7d9c1b511ce782098384c31cf040306b183bca3ecf0dbd05be45d9e1ce60d6b06fd84c9c1b51156782008378408220b408f33c2c6409320fa88d33c2cf408960ef28e33c100416760abb0765810ac15960fab085344e9e16760abb0765810ac13760dfb07bd8741a354f0a01020283fe41db20bb905604429e1ee204f1029886c9e1da20b408993c3ef41de51d27859d82aec1d96042b04dd837ec1ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14eb02018387c1b860ec3143c8e1e41b3e0eb904ea8a984090e0aa709078703c71620a871b308d42270f30f8904b24a1e61d62350902078e2c41d3218390c0649ee6137611990765812341ab60d4c9edcc3f141b8a22b902078387c13761199076582cc41b5635089b5cc3f141b8a32b902074aae614c60fde995cca1241c3d22b9827e837141c3e04130864492e61f260453105c813f261732b41027e482e65e823b409f9cc13f439ce0e729b9cc2f8c1f25273986c6835b276730a010a80838a266730ac1070183d241b6209790770494e6161216ae9c9cc2bf412e60a97026b8380c17a60bf29b1cc3fac08360ecb07e5826ec1bf60b7b0e834b0e6080204fd17ec8366417320aaf07378fba415f12fd998f4813f41ce60ac912f488904132a0d9505ca811541b6e09af072f8137c16520b7307b98e3a450821de7028a838541efa0b7d07af8367c1c7a053d055e82d7c48b22c190923812341ab60f5b026d83b2c1f960e2b029583aac13760bab05bd8286c08060453059c86d7415f2050502788103c15620e9906b083a2467312459827e83bf41dea0b4d06ad83d6c1d960fcb04dd82dec49d2045299ccc100409fa2c19075083804248e048d06ad82d6c1eb604db07658372c1f960e2b029583aac13760a6b051d82bec17560b7b050d8100c0a120ad3022982ce436ba0963057c8387c0a0a09d502788103c15620ded05e284dcc1ac20d9d054e83dd454321fbf07784a866140217330e5d8d3a415812c198200813f43a7204030b208356c1eb604db076583f2c1c560acb05bd8286c16820f9306e18256415f125e994208468273d30995056f8890263d30a4f0767889027dd30e7307f58106c1d960fcb025d82dec1efa0b7d1c848114a69d310f70543493a6219204fc9c74c13f4221e045b052d8396c1d960fcb0215826ec23be041b07bd867fc08052d6987f183e4a6ad30e7307be82df4141611b698b4c13f409760abb07e5810ac1eb60f7b1e204a9a609fa2a81020183e4c373609ba9a34c3b2c08961d289c34c13f41ce60dfd05fe8294c1ca6095306a982d4c09e60af3077b8373c1f9e04ef05ef83afc09fe09ff11548caa473912ea9820d83d6c4d5309f9077c86efc080132a99a94866fa4553041f024a8e2a413c23cc91e284e2a6599239c91b9483a64161e35291e244dca623de1e4f05df829fc6a523c4905878b4a61f8a36289a94c2b2c17960ecb07e582cec1ed60b7d06de84a826c53116911c48be240a8e36a1020283fe4090e0b1f07ec83c1c69120f9f07aa8cf241d3e0a55050a826d43236046499e4c280422360afc9ee4c3b2c1f960d6b025d84b9a73933a490200836f416fa1d9f059d812ec1b120ecb07e582b2c1eb612389e64cbd2474912cc99ca48dd2441920bff0bc78b1247e9120c987e28fd26161e2f498e3387d9a6e93334907e28b52276930ecb05658f12266930bff0bc78b1245a930b0f1e24870dc1595394985ff85e3c7c920fc517244f92658922e4985878e924313e3c489d24c36a41ad60ecb08cf48926347e0a009e24cb60408012c4988f78793c177e2389053f4a126080204f11a8482cc4364d2f8985538269c090e0d8707e383d1c3d6d2389854b8265c5b13048706c38151c084e1eb694c4c37c431420fd105604fa266d120e289744c26f41de5368985f383f9c090e0d8707e383d1c1f521c2713004d22614020afd07e284aec61130ff907dc82ee422ad2f0985538369c090e0b87026b82d5c26d60fb29e84c2ed44402136a9a84c3bb41ee1250987ec8361272130a0b0bb34a4261ce62ea1077948426080204fd073a825d41ffa0a5f0240836041c9a0d5b07ad83b2c1f960bab025d83dc416fa0ee909004bfc61cde27509bf8c6abc17763e6112c84afc643e2041f04f783fbc1e6e0d8f07178c14415da316104dd487c609fa0e731f58837f417fa0e5304a98354c16a604f706e7813bc17be09ff1e2881254381e0aed04c382ffc1b0e2f910c0d83b5c1d3e136b0f278683c1f3e0a151e3882cec15760ecb0215835ac1b360fab07b884a841ed2135e9e38c100416fa0dbd084f84a841ad60b6b07b583b2c1b960fcb06d58356c13560b9b05e583dc4283e0a3507aa83c941d6214bf0230839927d6330b11c288914415da2751145886abc13760ecb059d8e2c468a219169c58c2944081d28b185288283a6163040107768acc41f02044106a88e804355d2b3182008125452620a410720812a4155224a10d574a4c6080204fd14e88266417320459055783abc1cde0b6f0e078261c15de0d870c0d83b5c0866136b0c8b82cec15760ecb0215835ac1b360fab07b8836a415d20f6904b28683c095d29d193a88cd44132a09af052f83b7c381e1aaf04c383f7c13760d8717c88606c1d960ed7024f8116c26d6110f050a8683c1b3d2751871f8468456a315bb0d574cd46080204fd18a8839d412ea191707268717409753151882b86abc13760bbb076583f2c16760f6b06d483ba416f93c51820f82944161d34518528837da48a30a5107eb4e1461c5e0a5105fb4c14617de1aae9028c42bc14013f918957828025f230987081d82bf41e0e0f8702438111c12ae0b971a20829ca4b2309bb05dd83b2c1f960b3b07b5848da5d231a8708f3813f414320e19028c814d41e6a1a8706b582dac1ed604eb07658372c1f96042b0255811ac163609db021d82cec12f60a0704b5814ec160e0bbb028d8b3846fc21d071508839f4644211b69508c13f41ce6097d059e83bcc59420a0510088100c1e8636009008c13f41606048307824df86080204fd0739839d412ea0b750240836047dc20d5d04be8b68408920e330e2b4fb861cfa11b7057184c3c1ba20e851e7083964216d3ce1828483c7259c30401027e836641f320f0109064c38616360f1b07658372c1e761ae693b0c2b8c16153b61850082a9c1d4e0487074383c1c2d9e0a4705dc82a8415813161876582cec322d3e6187e5836f42c8d36618743838c414ce04c49530c2e9c08ce146e9130c39241f513c619b90839ca58c3) (ReplayFast.packedGroup 6 0x3ced9d468d60416fa0f7d04bd826f43c6d30ed96a68c33241db09a304df82fbc152a23cd07628f0b4147e232d14b68278476ea0d5b1ee483d6a52db0e7311568645c16760f3b025d83b2c1b960fcb073582fac09360e3b06fd829ac14760e0707ad8edd47b5a0ef3057183954167a0b0b078e8134c0a113dad8739826f412ba0d5d02198362c1c660f8b07448ad14173e04b907b4829145eea051e9156ce4b41f8a24ad1496810fa495b0ee30e5b82cec1e760ecb06e5838ec1bb60a2d1e7a8480413120d5c9196c116c12b60ecb071583aec35cd392d98068283a525b38f517c48b9d425760ff90c178d2246792051f05cf8bb34153d3c2d873988f34322e1f4f075e8793c16760ebb06b9839541d960e2b071d83bec12b6284c91e6c1464216d3dcd872c82c925b9b0e2906f6845a46e9a0ba902188eb32439b298905004fb361eaa04ae9766c3d54309d36cd86f68766a4d9b260d02004eb361be20f4706c38271c1452042907a488232499b04310cdb4e3361d1a294d07a64c336140224810df382b325e9b142507c94dd361c52054707a38121c1b0e0fc704e38e9325a9b0fed05fa83f44621a0df094a6c38a417ce0417024382e1c1f8e0dc71d26c425c1f512a4d827e839cc080612bf1a34826ea689b0afd022183e0c1541284d86ae851fc16660da504da4be361d2a0f1504cf49e3608020b710278826841d61238d87398112c1b160b5c9ac6c13f408a60f930f8b8fce447420b129f46cea3435452e8d827e8a2041ce5268d8bc7860ba751b04fd073982cec15760ecb0215826ec1bf60f7b02298a2041f25208d8500838a41be2112102a382b04090e0b090f6748c366aea0acb05e58f7d41d960fcb059d8d082621b0f470c9083d327c1b0e8d133a83d326c1b0e5513b049836134204b09d06c2b8c1d961ed29906c39cc16760abb0765810ac1bf60f7b15fa83bca601b0511167a4803614020f070723876ba6feb0dd7074582fca77eb0e0d05d64afd6158a0e1307c948fd61d8a2ea09efac39cc15960bcb076583f2c1676097b07fd83df416fa099305058ba2275eb0401027e839d412ea0a4c9e7ac3cf42ecd2cf590848283a69eb053d0771828b271eb0b9711c48111c1f0e20509fbac271472e92f7584ea83ae43cee120e9dbac100409fa0e7504ba839327aeb09d5023a4b5d6288e04ba9abac66fc4aeb0aed1cbac268c5871297584d1866fc5d51217587fc8cf2408092e7587838b624130d267587f385a3c22d12a75827e838fc234215bb02014b1d61fd60d5b1354491d6145619be9c3ac1464221e2c390f5f8116a7f6b110f161c8116c4f6b19ef0cdf4eed67e4a20a505768bf941fb20bb907dc83ae41c3e0ac51d5a8733c4a0a05191b0a8f2d41fbd3ab5850082bf409ae1757076b4f2d615fa097309b58ce541dba3fd51c9a81014154e09a702438361c152e0ae70701811d417aa0f6505f983b4c5e113935857e8a8d41bb22e55070182d94152e047502438139a546b0a01057e82b041e0e048707938139c12ae0bd9023a8390c70813fd58500836d443aa0ac1078386904090e0f2705ec8140c484a0ecb022d82cec472a110e90eac38a415fa2b550572839241f520b55186a837641c060a9702438295c12ae0fd307d94c35615fa040505538a4545e12048705218595a56ab0973172a81014154e0487073383d9c144a0de51320836cc15162254972ac280415fa0dd907908380c3c0a0fc8912ac280415fa0405055383a9c1b4e0487074382e1c152e0f9706e38380c0a8604a107e44ce562fb63fc491cac38a415fa0edd07be814f416be3495078386904090e0dd9072182b1c1d8e095707d982b941f920a6905444d256140209730c4d82b04080a0ff5055383a9c090e0e87073383d9c1f2e0a25148a837944c820db305458150a522b0e29057283b241c9220151db04d85615fa052517e282a9c090e0a9707018140c484a0ecb07cd8116c7fca110e900ac25a41f513fe5856482c525fcb0afd04b983fe4154e0ea704d38369c090e0e8706c382e1c1e0e0e6707b382a5c09ae0e2705b38375c15ce0dc70e67894140a32376507ef84dac794a04b3055982fcc1c0639391d524dd96144a224907ef828041c52097309b5891942d9e0be51784836d417aa0dd5076482d2417e60fa905608122c1ad20ad1051882d7c1dc621a49232c38a415fa0973025982acc1b660bf307018fa941b6a04e506ea83f241f520e6907458258c13c60b5f04e8886960a7a1b8e9f52c38a408ea0ee505aa88982754b0d5504ec82a941aca04749e52c25cc5e1209d305f982f5408ea04a504f248296399e35249f92c280415fa0fc702138121c1b0e0aa704c38265c611204049a92c2bf4604a0f0704c383e1c090e0d87022382a9c12ae0ed705cb83fe41f720e0307ef8277426752425827e826ec2bd616f89812c3f7c13ba3fc58b8f889225f8b0afd020283fe4354e09d907dc8728a478b2ab91ea282b2c13960a2b07658372c1c56045b06ad82cec12f6096b029d83eec221e0f7d07c98114c468a09a5027e82b24568a10c91fa2c13f41e1a0ec30526838741eb92b45820083684089123459aa28367a7a8b3c490fc78103a6a8b0e29027e828541fbe049f0bc782a5c1d2e0997024383a1c1b0e0ec7050b8299c084e0fa70e67838144a0a3c49050882b2c13960a2b07658372c1c5609eb058d8356c1676097b05cd83eec1efa1de707c98114c2b820e3d07af8378c12c60f6305af82b6408060b05020983c340a660dc305688387c149a096507ba83a241d5a0aad07e4829b41e121afd07a24941625d6040e9c82cb0e413de3c050229825ec16f60ecb07e582b2c13760f5b13fc488161c0a0e449e02cefe41f26097b05bd83b2c1f9609bb07ad813f41ec61281020149fe6418204009dfcc13f41bc628410ef38f6e44f721ff106ad82d6c1eb60ecb06e583f2c1d560d9b078d82eac14b6110f020a8f5e41ec614eb02018a1e41b860ec31c3c8367c4ef2178f07ef49de61ec614eb070f83ae413aa116e9ebcc13f41ec6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40107398a2cc1fe20409050482c041d0205291ad9838640a320535079a8a3cc5de62ff31d46860dc12f60ecb06fd83bcc171610d097f9cfaf416f61c5d027e835ec16f60dcb07e582aac1e360a3b0795837441dea0a9d05418b9ca5de704fd073989bce55e622f307c94abce09fa3c3d073948bce12f60ecb04dd837ec08060a3307794a3ce1ce60d73129e89ecc12f60d7b07658372c1d560e1b024d838ec13760aab078d828ec42e60f3d0c57485ce1ba22f3d1d394b9ce09fa0e8506ac8e8f274e704fd07398100c1d860bc307e183534167a049d06ae8102c1d7a0a85136682914140927b3827e8114c1f260d6307618100c741a09ba9ad9c13f41ce626b3022983e4c1b160ec3057183d8c257d26b38739825ec1ef60ecb0215837ec15760f7d05be82e2c38ad28b39120813f41ce60a190d4387b5c1ed60aeb06c583b0c1f960e2b0d2382eec080e18e702294a4ce143a3e031cc983bd454663ebd04bd88d0c7f812a338200813f412a20d5105a883d44086e053704db83edc1aee0f7710e982784169a2ae307ad8136c1f960e2b05bd8286c08a6098304fc891441e6d21d3874e84e9c55c60fd7146983f14178a0f37025b83d8c308e0d5906bd8554c090928d387398faf412f60d7b05bd83b2c1b960fcb024d837ec0a0e0e0707ad8f184149a0419079a828341c1a0e77102983bcc137a097d029e829dc22d20ded02a38121c174e0467028b8125c7f252053859e890827f270a7d04c5826f43b6e3e7d025b8378c14e20d6d023e83f544b270e0507a24e64e080204fd1ea18def44e863093029e8ea3433ae04f5102e825f41aa204d11526838b413862f4d06ed4c24e08023b4304a882d441ea204d1029b826dc1f6e0d7707bb82bdc13ee0a771e61839dc274e2ae307eb88b8c13c20d4d1cf18ae8c1e1a0ecb095f83fac12f62bf507c989144096e0de31fc883cdc14e20a8704c383be41d0e0d8707ec8299c1f4e0e0505a24e78e09fa0fc505e283cdc096e36390c2383be40846143e9571c146472ba2d5c9171c39cc1bda376305e2812dc308e097b07658126c1bf61db707794dd8e47122e751db1c3a541d32210308b48151c168e0f47024383a1c1b0e0fc7029382e9c08ce0de7028b8125c1cae04d704f38385c138e0d5709b58ae8c1d96097b022983e4c12c61b87025b829c46b452ba3827e839cc13760dfb02838e5f26b470a0107398888c1e8233231451838f412fa0abd04de83bcc1bf60ecb04bd83e4c1bc60d6d070282b84168928a3871483ab41e5a0431070283ea41faa159f04b683d1266470afd07ba81034149a0a03052183e0c1e1a0fb3152684afc12fa098b071e8a37413660db509c04888e14020e29057e829f415820fd118e1825f41c7a0ead07ba83fd409420a4d070183f24141a0f0d078984afc1ada098b05f4811f263870e73055e8a934137a0b43077982e341bf60d6d0765858ea798704fd0e978403c1d96040304bd8b5a2618738f517c48b9d44d192f4387e282f141ddd2743821b8ed0e274e12870d438645a46871eaf0d434f50e1ce60d73059e8d10c40420d7b05bd83dec1b960fcb02158381c1eb60abb04be82674149a051d1b064d10e5d820e19079a810041ce63e83094386a1c1aa20f5110c183b2c13760dfb0e83835ec1b960f1b051d8127408160a8490c1c25ec40413e8382008cc0c3dae1a87081b835ac16d60f6b057583b2c1b960fcb07158356c0a760e7b05e582eec080e1ff11ac68370439ad330382008140440420d7b06e5829ac1c0e050902698d83242070add16e64f80e08020e7307f88102414120f2905808a6f45efa0d73059e8800a480704fd071d826ec33320f5c9001c13f415c613a71b1c8395408a60f7d04bd835ec251e051907658372c09a60e1b071d826ec08f60aab06f583c6c14760403078e862bc6a7a0dd1054283a14140a0ad9051c8288c089a0ef897bec13f41ce6367d04bd83dec1d96042b04dd837ec0a0e0abb1cbec100c1de60be304de8f9f616fa053505254d9f61ce60f931a3e84afc1de60bfb06e5814ec6a79347d827e839cc08960be30201836ec1b96053b05ae4def609fa0e7306ad83d6c1d960fcb04dd837ec16f604031b9c83bca537b0ef5179e8baf47d7b0f6302294baf61ce6097b06bd83dec1d960dcb0215838ec1bf60507051d82aec1de60f1d11c68c8f478c12f3d859e83d4c1ac6049d0229850941475233d873983cd40a160f7c9a9ecf68409f9253d86ad83d6c1d960fcb05bd838ec13760a7b06fd8d632747b0b83078882d32647b0535073e8292a787b0d8b076184afa687b0fc506bc8e2c4092a2504981ec3f74087a0a3d04be82cec1e760abb07658372c08560e3b04dd828ec1ef60ec5125c4a77613760fbb0765838ac14562c749b6ec26946cb926dd91e28efe275bb0fc51edc88d746eba040e9e6ec2b2c720a3d451e2483f14081d28dd84b982b5c6fe920dd84bd83e4c58c233809baec50ec7891275d87f1814341f592b5d827183cf45c01235d822988ae41f252d5d82008354416a20b709caec36ac1f56315d8765810ac1bf60abb1e304d9761ce60f95022a83e3c50b9325d827e82f141c3e1b3b1a2ec100c1ec60d590d124a17616523bb504f7481767d1a3f9d9bce86a1a5f3b1d270c8b4de761ad60f6b057583b2c1f960e2b04bd82eec080e3a1c92cec280426260afc94cec35641ec604f906c9826141e09369d820982b8c1b253a9d84bd83b2c1bf63c60914ec10041aa21afb07eb4d27609fa09bd07098292c1b260a3308644fc7609fa0afd07ec814e4098a040307898140c1c053d1d85d383e9c090e0d8702a38261c2e5e1480908ec3a3c135e0faf06b7813bc44393a1d82768fbb43dad321d821c8d072443b31ed0d4382bb4250d341d86b583dac1d960fcb07f582f2c5fd93fed87b687c5a5fdb19bf077c4dfb608020e59027c856bc13f20b4106e0827047b9a0b050212810e4140931ed857688c3243db3ced07394fbb65d1a04529776c39cc1b2a0b9507ca81154165212ea9176c2bb470d1) (ReplayFast.packedGroup 6 0xdc71ceb894e414512437850082bf455ae0ac106c682ec45dae0487072382a5c73ae0fb518768ca5c64ae0f4d07c18380a73af042906e382e1c082e2cd705664bb5e0a8e0ec70a4083ed408512ad787838b9d4090e0fb508ad4b35e14020afd07a683e0c17ea0e0305608148c176218ba9babc280415fa0f07072382a5c6671235786bc828bc1d8a25569aabcdfc46b0d255787c682ffc13ee0aff1d2b82bbc4cad2e57870582b8c3449265785768a95a74af0e5f1d8b4a95e137e2c56992bc2bf40a460e2307704b15e6b0e0b23102b4915e50ae0aed1ac34a15e16460aed102bc6abc13760dbb05dd83b2c1b960fcb025582c6c13b6043b04d582a6c1fb6053b07b58a89a432f0aa704d38121c1b0e0f0707e383d1c4e2d329787f38fa241b0e0a9907a389332492f0b3b075d83b2c1c560d6b04ad8613c09aa0da8938bc709c43993b178739826541b2a0b9507ca836dc1f1e0aaf04d78297c1dbe09df06ef82dcc782e040f07e2812541f1a38b11d134f05e0a320eed1e33827841ca2358705518415c16461aaf15f8838c413760fbb0765838ac1b56045b06ad810ec167604fb0515813c4136a0f7d05be8dae415a20e3d055e8703c13920dc905e483c1c150e0987024383a1c1b0e0a2705938299c084e0fa714b3828541b3e2849070f83ae413aa220494b3c10041c52049f056987aec424e0fa905a083fa416620fd5070f4f19e08020f8d1ac382c8c355e0aa3082b83f7c13760dbb07dd838c4152a0ecb06e5838ac1b56045b06ad810ec167604fb05cd828ac136a1de705be8b61c78920f5f05688dae46dba0d9f050a8127c15a6212705a083a8408c20b3107308298412ca0e1f0726810cc1eea235b06dc83c4c34ee0ff904e98bc22424f040104fa810841c9a099d054e4e89e1d322eec9513c100449420a19028c814d41e6a224715238d31c1b520bf107f88102414120a3707478113c159e0bcf0580810bc1bee0a9507e282944295e0b4f06e88eb1c1d7a0e0d06ae4eb1e1e9e2c4717c483a4c080a0a5907424d31e0802095106a882d441ea204d1021b814dc136e0d7707bb82bdc13ee0fd70cc7891441f8a3e47073b8b91c14ee053d09774f91e1d7a3bf49723cc30c5f1204b7128483fe2548f0fb704a7836a2448f0f3706c7836a2588f040106d48273c1d020b4f021783d3c1bee04b1054a83f1461862f8905c783fe41fb20a4496c3cf12409e1358782008cc6c082a04b5055a838d4166a30fb04a8835441ea20ea904d4810dc0a6e09b707db835dc1eee0af704fb839cc43da0a771103827844a0e217b1ad58114c1f260f7d05058b9ea4a0f04fd07398c5a416fa09bd1d4e8114c1d060d6305a683bcc36be0d5a9103c87ec1e6e1b53027e885ec08a60f93050e8928472ba0403114e83f8c36760ec3073b812dc1bda0bc5173a88e24274e0ae31bde8ed8a43f70d7918bd885ec09fa0f9312508e57408062d5d020983f8c1fae2f43025b8c30c1ced30fb82008e9ec08120a09025482aa462f6217b07c9813f44942040307618900c1d960b3b106e4c5ee7d7a217b84bd8c5741ef52e7b827e8a9a46f7a1aa09d3dc39cc44b637bb021e828f423422a75059d82aec1d96042b071d83dec61720f929bddc13f41ce62a5b04f088904132a0f95022a836dc149e09af072f8137c1dbe0ddf059482b247e763575058882b2c1456295b0765838ac12f60fbb02298100c1e1a186e9f9dc13f413de265b1e2482b2c14560ecb0715825ec1f760453020183c3430de04fd04b98a56c16223c4905f0827bc159609cb051583b2c1b960e2b06d58116c1ab60b3b04bd826ac12d6053b07dd83df43bce045307c98eb7408060e3d07af8258c1bc609c3020982d0c7e8a0a4d070f89e34089226dd07ef83dd415a2184f024f88d6c137209710d3b8f4241ff209f304e9835541d4e0e87146e48d6e1402259d0d208101415821e8f07534a56e4cb609ef1aba838441ef229a105654996e081e0e991a1e4a96e1ce6305b11e04896e5b36316908d083df416fa0e7311a08c16e132a0f95022a836dc149e09af072f8137c1dbe0ddf05948e4125b3709e11cf4839cc1ec6045304bd83dec1d96042b056582aec6aea3c4908d08ac6c7f820f95022a836dc149e09af026f83b7c1bbe0b2904f78103c1f8a3d44958dc397c6f81331b87398c0f41ce62dab04ca83654172a0f95022a83adc1b6e0f8f0527826bc1cbe04df076f8377c16520fdf076283a5443d609ef1cf5826d408b60a5b072d83b2c1f96042b04dd83d6c1ef60f930ff88278479b939eb820c81464687a040e90f5c13f47f6a306b1c3a81064081e325d143582d7c7ed6345d027e88eac1f2609c306e18beac1a993f6b827e827841c220fe10cdf8701c13960b7906ac8372c27a6159b020182e6c1c3e0f9307618119426e60de307f18367c1ebe09d508b48151c090e0ba702338964a50d720810ae04c1ae1f7629dd0715891d25f570d5b026d83b2c1c560acb050d8bfb24757097b13da87bfa5b570ec515554d6ae09fa0b3b025d83b2c1f9609bb07ad87204080536ab8ef3838345ae93aab870687d3a55570401027e839cc52660433168582e0412a20d5105a883d4409a20437029b826dc1f6e0d7707bb82bdc0a020a8104fb8932c4de60ff315ae829dc404204fd04b9825ec16f60f7b076583f2c0856049b05ed826ec1eb60abb020183b0c17860fc313ae835341f0a0e7704f0812dc167a2ae304be83df41fae0abd020c837b4178a05330a4082adc0a8e09d502438135c26d60bf302498b002499704fd077e88d2c1ac6045306bd83dec1b96042b070382aec467a205291a5c13f41ce62b8b022983e4c1d060d8b0779837ec17f60ecb06e582cac1ab60b3b054d839ec13f60a4d05a682ccc1f3a0e0d05be82c4c1c320519029a8361408720f1095c5c13f41ce6097b06bd82dec1ef60ecb06e583f2c08560beb024d837ec14d60a3b07958106c1eb60abb077982e2c3b6e0b7d070c814641dea0a4d05a682e741c660f11055c813e41b060b59028482a725a17)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bf055f9e90296835341027b9ee02a683434131c09b802868304fd073988dfc14a6095305a983a64ff016541b740991046d1e0fff0200813f446fe0aff3920839d412ea0d7505ba83ff4176e0e4f052f812fcf483048106c0827f415da345eb920c2944b88204f7020f8268c45d95c418217827dcc7020fdf193b8287ac88304fd073988dfc1d320e952bc08294c12a60b53027b9fe0645da0b2304d18107c78a22d28abc0dae041d5209a93dc0c2bb477fe4e00b5c0d06041f1a680121c098e0615da4800a1c0c8dfceb022457072782afc5bbd7581873988dfc1b2a0b9507ca811541f1e0a5f06ef82ca4687a09eea0c0c39bc1c7e0aed103f5ba061ce60a19029a83cd485020fdd021e839bc1c7e0b7f057694a067abe2b5104be50a061ce6508107ca811541d6e0f8f05578297c13be0ddf11bf83e3473d6780104f75420609fa0e7311bf984041bfa0bfd05298394c16a604f706e784a841ad60f6b076583f2c13360bcb05ff8463c15da2975020f8f1441f8a38f50bc78b9d4432e040510ba829641e4a0e9eb080c1004ec020f8102209b80615da2f5ea700c3e34cc017601ad0082bb45d1d6601820083e0408822456ad00c2bb44bbd6a0187db82ebc1cbe0b3f075f9100284030999029b826bc1f5e640102978268c4239640186bc8dd7a88030aed13af5e00615da355eac00c2714d0030aed1dff520061c6e0aaf1a4f5400642fe323eb000c2bb44ffd400184bb839bc1c7e3c7e9bffc3b1448ad27ff87628ad7a77ff0401027e88dfc79fe0a75073a825d41aea0b7507fe82edc08ee0e4f06a78297c0a7e0abf02408360413fa345e9e7fc100409fa237f1aaf8366417320f99022c838dc166e0a8f04c782abc175e096f168f48dfe1eee09cf05b783b7c1e7e0d7f04ff82bb448bd217f8588899fc09520dcf1baf499fe78920a2b071583eec6a5227be9e3fc133c23423b49059d491fe777e0e6f071f82dfc40ff11a1059d83b2c137627bf8d578f57a777f23bf0754813dc55c523bf827e839cc5a7e0dfd05fe8394c12a60d5306e78d4a4557e0dbd05be8c63c3b3d2abf8200882fc16821baf06d58356c08760b3b02788849c16f920bf824684a8408020d6b05b583b2c1b960dab029d873ac1ee12d3f8200813f4647e054104cc8366417320f99022c82cdc151e098f05578ac7a647f283f07c78293c14be04df12ba8e95c13dd283f82008ff7c1c822f5e9fefce57c14ea047706a783ebc12be053f079f82afc52bd2ddf85768a57c4bbf0401027e828645ebe0e7504ba835d416ea047707278353c12be053f079f82afc09020d8104fe848041d960d5b164f829325ebf355f1bafc3e3448ad275f853a8253c48bd2b5f91af8be741bdd235f86bc8c17a7abf0f8d1ac34b57e5f3a305e9aafc3e34134635869cafcfdd460bd295f8200813f470be245f073a825d41aea0b7502408360413fa0bef04e28d17e4b3e0e72922fc3e346aad385f86bc83b1440bd305f87c68b15a40bf0f8d0200813f41ce62457073a825d41aea0b7502408360413fa259f964f8ebd41ab60f5b076583f2c1bf604bb05bd82df41efa045307c98112c28ad2c9f8591883b2693f0401027e8150413320d9905cc83e6408b20b3705478263c563f0eaf05d7825bc16de2d1f87b783c041302204f0717883bc13c20aef054a83b1465de30e10e078264408a2385107838261c090e0d8702738109c1dae1ccf09b58645c12e60b3b055d83b2c08560d6b06cd837ec1f560da907b882da415d20f311d9c8a424479e0b2f04c589cba65df0fc506e282fdc165e0e73187088fd4236e396f05be483be1ce6368f054a83b1415922dcf05fb899bc1b8a0b2f187088fd4322e396f859d83b2c1ad6049b06fd836a460ee0ef29337cc3846f823baf0e6783f1c084e048706c38645c154e098704cb85e3c42ea3f2507978925c095d3baf8714839cc12e6332f059185e3c08a6304f054b8265c090e0d8702738109c1dae136b0c8b82cec641a0ecb0597835ac1b360dfb06d483bcc16d20ed504c583ea4479e272f85f9812bc16aa3d749997c645c16760ecb06b58126c1b360dfb0714839cc12e60da905b488fd41de6098b183b83b54165e23cf02578483c7e4a09d505538269c1f52048706c38135c15ce136b05f982d5408e923cf871982e2412c92dcf86b883f1461c2232d0c8b82cec1e7604bb07658372c1f960d6b024d82b6c1bb60f2b07ad836a41e223e4f1ba7813d41c9a34f50706827326e9f046f076688d3c14de2ea11d5548d3e5f122e7511c48893c42ea3489057483cbc309e04ae9f27c2c8c2f1e36ab05a6829bc09ea38f502374893e61862f89173a88e24165e34891f6683612609f2e5707394813e138a0aed14c782cd41346257505888c3846f8204531ab483cec1b960aab16704a63e13463e8e98c7c2aec39de38209f47cfba409f12e8f85478ba426d1f0eff11ab82bfc1fbe0aef04df82ffc085e09f706df837fc1ffe0a2f050f8271464ee0419028c814d41e6a0ab50d438123c1ad60b6b07b5813ac15d60ecb06e583f2c08560e2b07f582c6c1336097b058382f2c1d360bbb028d8101c2eee3f9d023f8afdc1fda3bf71ff6825fa77ef33f711fb4afde15da2aaa99fbcdfb45f1923f782008280409fa0afd04b9829f472ee045f190e8d0741e3e0539071c82f1414e2139b020182d0447122e7502a38140c1d820487070182b0408ce0517024b826341e26207705248bedc7e3a375702a5811f272ef2a77027e839cc44ee0f1f1a4e8a6741de6369d02014a9de1d1a37b6993bc268c63d9227785e2829c46d9a329711c48f474476e173e983bc3cc43b6d207784b8825e440192fb785d889ce26f6f0e99026e81324526e0bf5121b48ede0a8e0b4702638121c1d0e0b8707e38149c08ce0e6707b38395c09ae0a4707738381414020afd04b98275427020e4507a283d041fa20bf5073c8124c3cb60e0305f98d1346a6e04cd07368409a6a6f0973054583c2c08e9293785008e0047c1a0be7020b83ed4090e0b870eaf8e3341e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdb7023b82ddc1dee0ec505769cc82f7436a01027e839ccb9420dfd05fe8394c12a60d53027982bcc09ee0dcf07e7813fc1d8a71a1028c83bb442fe247eb8d0c2c3c95421a8706b582dac1d960dcb021d814ec335e0bbf2360829fc1d7a0e0d04ae52a86f9420a7f236082efc09da11eebe50c3db43c9d5ca1a450810dc131e0a4f06a783b3c1d8a0aed12ef9600460bd48a184b99f4841be60af705e783dbc1bbe0abf07bf83b14a6420d71399083db409da0e7f236083efae64325df16af54c861e1e051907768b57afa4362210762914841cde0bf7028c83bb490014521a31092f04c2420e0f028c83bb48002247eb090c2bb4bc420ea917af57886ac42040f331091f041fed5621828c94002cc4325df1dff5188617ba0d77029f8143c1d8a0519077694002c4430d71074c9908417ba096f026f814fc1d8a6e00b210c3e34fb820aed07629ff041c6e0a8f0557839bc5d224800bfe0d2f04ef8209ef07f78dffaef837bc123e083aa460bd47c19d8b8dd7af7830e7307ee810f4a5014bc191bf82edc1c9e0a5f071f8b77afb8304fd04e295e04156a09a334e083ff4176e0a5f071f96802d3830401027e95b04cd820d9905cc838dc151e0aaf027c8c004350d56c1873799b0615da331aa360c37b4ca820415055a838d4166a54c104bb839bc1c7e0b7f07c682bb45fe230faaa60d83041d6e0aaf052f8277c1d320f8d3ac082bb479fd60c18200813f446fe4b41073a825d41aea0b7507fe82edc1c9e) (ReplayFast.packedGroup 1 0xec53c3082654136e044f07578257c15be0bdf30009e184132a09b70757836bc1abe0adf05ef96802f0c3706106b7813bc1d8a4200b830c2804f74204c104a8828dc166e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96)) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 28, 45, 65, 73, 85, 87, 88, 97, 106, 113, 120, 128, 153, 172, 193] := by
    by_contra hno
    have : (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 27 : Nat) ||| 2 ^ 28 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 153 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h27, h28, h45, h65, h73, h85, h87, h88, h97, h106, h113, h120, h128, h153, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b13 b14 b22 b32 b36 b42 b43 b44 b48 b53 b56 b60 b64 b76 b86 b96


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ff81ffa07fd0dfe05fe80ff61dfc0dfd02fe867f027f700fe0f7e83bf40df835fa0afd80bf073f419fa04fc18fde08fc00fd0fbe83df01df436fb05be01be875f41af80afb865f025f402fa1e7c0e7d819f069f414fa027c1c7df063e023e821f400f83f7a0fbd81ef06ef4177a03bc1dbdc1b780b7a19bd04de00de87af60ebc06bd0d5e82af00af7872f032f4097a08bc00bd0f9ec1e780e7a0ca502520452e00a41f25079286cf01c961b240b25059e80c907497e0d240525019e874f034f4324b04920092814f43278127b804f078f41c7a063c1a3d051ec0478387a0c3d0f120712f021e0312868941448107a0225800f07094184a04241fddc10481fba002503ee0deec17b83f8a03dd07e203e2f86f107774178a03c41dc506eec1b880bba05c50cee04eee19c409c500e287b103b1403bb03620f6e83b740db835bbc358815ba0ac50162016e873161cdc0cdd026e8237003770fae066283d7409880ebb04620dae8031416b806bbf8757035740aba195c095d0fa2c02b81e8a1e5d072e03a2e065c1b450d2e829702d1404bb0e2e062e8117406883a8bc1a8810ba005d02a20fce865160f9c094500a281e706e770f2205ce839140c88348b01ce05228767404881b3be059c1c450622811102114008b0fc20cce83e1413380f0b806706e14170a03841d8506c2c3d380b0a198504c2074ef00c2034e87a141d080d0a1a9d86a102a74150a029c1c9dc1938050a1c850642024ec0908110a0085044e004efc3e381e3a071d0f820d8e83c160b1c07050d8282c100c170e82068280c740a08320a1d1d834701474323a0904091de0104011d0f0e8387078140c3b07020d0e818141438340b808702814040a1c041c1d830103074080a08040005f020e0ffc820741ff0003a1fed83fb01fe437f20bf807edc07f03bf20df902fc0df6c17d833f203ed04fc0ef6f00fc0f7c83be40df035f20ded82be017b405f21cf819edc19f009f218f9047c007cc3ef01ef209ed03bc0dbcff00f60f7682de41dd80dda1aed82bb00de41af219780979c02f005da1e790e760676813b618ec08ed007687db019e783db069e40eda1b6c0a79013cc16d838f20c7901b6023ce1d6c0d6d043c815b07ee60fb807b90cb6825b005b7c3cd81cda1bb905dc01dc836e6066c05b90cdc826e006e70d360f5c83ae40d7035720a6d809b071b4157202b81cb9e0cb80c6d025c822e011b4017304360f9c83ce40e703673801b02ce43f5a0fac07ad80ce074e41a7205381939f86eb02eb4075a09381dad009cc3c701c7206390d1c051ce02381c39061c810e036b40b5b041c001c866b413583fb3c1fb00fb201ad0dec05ec80f661dd819d90f568276007670f6c076c81b6435b01d5b03560d5682ab4055805b3e1cac1cd9066c81360236401b30fac07ac81d64195836b382d6012b406b21d5808ad06acc0ab0015a195904ac0f96f00ac0796879640e58365a0b2d80cb074b404b21c580c59c1a5808b2052d0c960496c025800b21f990f160716fe062c1a2d07cc828b01e64045b0e16061686e641730085b80e6076641b32082c05990016c13303f9a01990f4c07e6f03e60de686a64153005321c99832601264179a03cc1dcdc1b98113200990f8c078cc0b980e3219cd058c04e6f80c6074641a3205181919048cc03983c320e19030c0d0ce0a1802190e0c8306010643d9b040c000c87fa41fd01d9bc0d980fd21acd0df4056680b360be80de902f4867a0733704f4066687ba41dd00dd305740e74833a40998119bf0274006687d341e980e9a1b4d82d3023a4069a00e81f69c1ed03a9a07690db405b480da61d680d6906a68153015a7865302534029a01681e4d0f34c1c980c9a0e6903340d34e0a681c690634811a021a61a4c0a4d0fd4809303ea7c38980f521ba9062605d480ea6044c084d002687e3076a706d402d4866a4135003530f54075481aa41f180f1bc3718155202a905c60e54832a604a808a9005487ca03ca703940d9482ca407183a5306940294864a412500253fe1e281d8d06c6816306634131b03140d14828a403180453870a07a341d1a0428002907e4c0d18351a0a8d01460e46f03e40de482f241b900b9219c9827200724191a1ec80ec9c0d90091a0ac901640446c011839920cc90f860786f813201c3401921f480f4903a4c361836920b4901a40ea4e0b0c030d0e86834301434321b04860086878341c181a93c0a903292094900a40306879261a0c0a0d01068703019270d240524809243890181b06240206820340890001bf04240ffa801241fe80fea1bf582fd07e2407ea0f880789c3710171203890efa06fa817d61d8819f506c48162066278262027d403ea1ef40ef5037ac03103d120e8903440544e02881af50e44832202bd602f41cf5067a813d063d7c11e801ea1f7507ba03ba81226088800890f84814206dd705ba01ba875d41ae80aea19098242004243c1219741a09e097401750f3a80820702418130204040487fc41fe00fe386fc039d40cea1a740a75809d02fc438ea03f00c75fc08e810ea0df102f80cf8827c600741fb500f887bc03bc707da037881ed435e0376a0af180bc02ed419e203b41db5e0db405b50c78803c07dc41ee30cda04da81dc4036836e382dc07ad41d6a06b41ab582ad00ad4396a0cb404b5f045a005a87cd41ce00ce21a7183cd01cd4366a0b340071c06681f621d35069a029a81ec619340935009a878d038d7818d068d40b620a3402350cd8c136003621eb107580358e1c340c35021a86ac020d600340ab10fea83f501f57e02b01cb10658812c002c43e630798039886cc437a817ab82cc00cc43a620d30053101eac326012621dd506ea0098f0f1802ea867541c600c621a31828c02754046201d41c31c18600862083100180fe8c1fa00fa21ed50de8076af81b502f4435aa03d01dd106e8c0ba033a201d10f680768e06d01ad1056882b50334602d408d1006887d406d47873502d4419aa035004d5046ac01a83eaa0f550ea803aae1b540d5102a882d500d561950095100a8879407557f8355039440ca21a5005550528c04a038a2195504aa0628e04500851002887e4005541f2303c80dc882e4407203cabc1ca80caa1d9106c802c886646099001910f48869502957012a0e2a8315408a81d2303480d4882a4410a80523e1c900055064881240224401230fca07ca87c440f28372b82e500e541e221d94071106cac0b28332a09950d880588f01880e88834440a2032220911804407844032a1a100a11c042038221e9506080208c10201d2a069500080ff0fc1fc0352a0be101f0054a877860de005e10cf080a507257064a024a8278403c03dc20ee181b806b8415c202e01ce1e0ce004e10470803807d841ec3044a004a81d843e2836c382d803c5406c21d60071583580158432c209601b15f058a00b0879841cc00cc203158698074541a2a05141915c1228022a1e15070a0530c04c00c2a1c6106300d0af0fd007d081e84374017420a15808500e841b4219a01c15c1828082a081504d0000ac3fc803421ea107500350fe1aa00aa10150872803284094307f2045081f9437c8014387c802f9407ca1de40de50790c0bc80e421b2105900cf2f04f20190807943dc83a420ee5834801484324209200121c3c400dca1ae507100572c05c839ca0ce502720c72f818806884144208e402210072c3ec81eca1c2106100210e082000210fe083f001f04378303b201e086d9416c806cbc3ac83b820d6506e002e086706056409c100e087b003b0703600cb286b0412c81583016000b28799439801983f02600460803043e801cca066583d00699414ca07401b41c1680068202650e320ea0835060540194106328119021978019069043f4a0fa41c4103d2c1880088208410dd20020e0ba41f8107c080e902e0603801d8106c0816006607c130003021e810ed2074081a060da405a50d408669026970140064081204110001030f80078081c0403483603c3d481d4a06a50d52055280a961ca40b01018083400640704800f0081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc10f8d87dac13d53b698aac8cc2450d21fd913708ec0415f62d610f7585bac3df22f090ec685634166a0acf0f678e1a4180609430b958754c19e63b1114684e1a66c9228d09434c7be4595229a91ad48343c45120ae910d48206416d6081b16b08b5246b1135a984e2858bc51e20b8e94d4c227410ba2ea890d4c75ac6d522ea99f04858ba6d530c01060c8206414820d0f0ecc82714171d2ca98600822742c5e3fc914248df246852081b050d82dac19d61d6b0fbd8341c15761607046e8e2c418320b3d0b9e8290410c61d9905508348c171e08b505228223457420a0b1614c754c1595342996b08d9246ce138298ea98334c3b960cab10884ff2619ba27c91be4c8ec42c7127c986008227415d232c9040d8286c16d60ceb0eb587dec157608dd0bcc879f414821dc1045a8280c111a39909964c3004113a2d6116a4856642f32167d0b7b8a4c42d820a410eb5823ac16d60ceb060385c1c716208ad0b314b526113a08dd057d87bac2dd62f090ec682b3c180639909b24c7c74133230e10b7b822c47122158d0fce87b3c4a620bca9c24c5d4c15e52849840087c743e7a159905cc87e742dee0b8f05e585d4c3fa60af30b058bbc26b13089d040c8e64412060acf16288763411ba3fd1178449a2610321fe91544c23742f320a409144cec042c722d610aad82dac3ad6316117844c226191609431f84c334c19552f098600822c4196217211798829026613097d0f7c8f42642e216f70b178afc47c1223b11478898442c713e09860082274476208ad14788cbc42c720b8f0bcc859f4138a0d0f0ff48a026148230098eb5823ac7fe30b6b06758301c2e0e3bf19c588598a57e31f1d107882b7413ba0801147882e3c55e21d530be9833cc14162ef19908831e4188a16210b284abc62ee61eb89978c3004113a3671046e8228449e31f7b1c78c92442b1128f18ecc82e646ce120f19ed88754c3c561f1d0b1782df43e7a08bd065e8d9c414f21d990b7982e3c11a61e0b0522485c6133215990b178d9c61802089d11d8822b42c7228d1046e83064167a0a410eb5823ac16d60ceb060385c1c6f6338b10f3149ec6148208910f644aec62ea61f730f5c48ec6115a24d09ed8c7c7419e61dcb0fce822f42d7a0a7898d8ce2c4112921b18f8e85c2c3e161d530ba98772c17a61f730fce87c44140615b89a58c7b242ea226909c58c558c3ca616530509482c64e020cfa9f98c2dac10352f318f08832446fa23e109d98c5cac12852b3198c8856e2666317530fb948cc615e6175305e54b4c63fd208191818494c62ea60af31d884a4c61a620cb104c8831e419e60af30ea985d4c2e560bcb0f218250c65c216830f67490c619d60cfa9c18c33ac2bd52831843685c7260630a41046e8ff462dd61eeb057d4df46159e1f2b048185d4c3ee615b891e8c2dac3ef53dd18fce8b7463aa61dca9ae8c5d4c2fe525d18f8e85dcc3ee61d530ba98772c3e561f9d0f21856f471212ad18aa98754c13a522d18b5c87ae412061f109a68c28e449a32f1116a84e3462e821f109468c300417121f7b067d82bec16d60ceb0f758206c2e36099b0b758a9425aa30c0105c48556c16b6175b05b5833ac15d61d6b0b4d8286c19362a518520856243b120ac11b484b14610021f1d0f9e856643f3a16f70ee582f2c3aa617530ee985dcc3fa60af30b5c831e464221f1105008594273231eb904a18c6463ee617530f954fa4614161d5305f94da4614e229a09348c2e242d360adb0f6485d943af13c918ea98282a59231d890fbd8924616d6171a9c48c220c3c860a790b958fc463aa60cf29788c556c4e82271185b585a6a7623091904cc8c8442ded23118fbd833ec16d60ceb0b8d8266c522315891888c5fc43d9121119a3087c727c230c91056787be45181261185c78271410320d0e9908c5be42d060a789e08c300410360a1b1d8082dac19d61d6b0fbd8226c16b626e10ac48762457c30a3904e08228414813de18600822345ac221c104678206c16d61f7b13708bb867e422a21052049b86113a16fd047e8237265c31f1d04c682344159e16f706018e38611061f9c9470c2634790130e18ea882d4446c216f70f6789d8619e616830ea985cac3c85236184c88fe827ac30a030fce4b586111a0c8d054687b3c79020ace98b0c7c742b1a1d8d0f6782b3c57420acb04e58754c19a61dcb06558d1863c8609430f818300c3f3930618456858ba40c3088d15d04fe863aa20b510b7b87b3c2d061e7895d0c56343b1a1ecf05678b6862eda086d0f0e49686103639a185b5875aa53431ec90454834c243430963055685ab41a3936a1840082784125e0a810fa98234c136638a09650c258c11c60ce30f244e2863cde08cf0f244c286113a163d0b0c4fc86180225210ec48226c19360ceb05758286c2d760cb10f6085ad24a430c0105608570462430cb115e085ad27c430b890658822c4152215510f644a88618023fc10ac48226c19360ceb05758286c2d7608b10f9082ad27f830c010590832844f8308b1055a8af06143633c1867582aea4783089d067e85df411b935c186008206c2e3608b105908562243831d6b047582dac19d6081b0b8d8266c658315890ec48f30617120cb104588572411521ec89460c2a34120609429060c76343caa16b497a0c2bf43efa08dc93a0c300417120b5b0bad833ac15d60a1b064d856243b120b210bf8834c47c8315c90f644b9061802171b0aad856242c7208390fbe822841482089d0eb585bac16d61eeb0aad82bec2c720afd046e49e0618021d6b046d82b6c148209390fcc875443af125818648825c443021d8898c0c22b4119d2181844e85c6c3e360b6b0fb587dec13d63281846e85d5417813c81860082e2411620cb105a887d4461030c9105488fc0614821ec9047589c0619d6099a9d80c227410360a1b05b5833ac3ef60b5b0b1c820e43f7a16fd046e4840610020bcf04d78307c44012601840087edc18ee15771100c2a0478031e490fa98d00611a609b29200c20042aa616b30540832bc3c91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30e105678d2341a612b8d9d5a85f046b1a1fb70bfc8d3426b1b089d04fc88c34171e0c090ac485c6c15360b6b0f7587dec1a0e0907046e8bc342c5d2c8d8b8c8e242691b1e111a74492362ac61fed0eb2826a42d8a17930ef64bc362ac638b10f318598c2f86330d86518284a461b1f1d0ae2893d42b1208f11606855f43afa1f9d05e585d4c2c160c45068c85bdc17f22a2104468c7d2581b089d137a83464113216f705fc8a884111a1d8d0ac682b3c3d9e24590b228348c2c5e31f5066e823743ef63ff1067d4c7d63e3a1f9d0ee58754c15962ba0937ac2004188a0a0b0b058754c2ea60a7305a98a0e249eb089d0b8d8326c15360b6b057587bac15b61f7b068385aec120e08dd106083374159e0a8d1bda8c3842c5e089d0ab18e2c43cc61663069e85f0c1a4616b50509856343f260b930f678b0d4148a0d190b7b82fe411f137b5840087c742afa1f9d0b178772c105638b10ea985b4c3cc60bf3056987b0c14460a810687857a42e093ab586008227478aa24d11468828e411ba1fb7066e827e446aa2ed50520859047e420b550446876342b1a0acf0f67858bc406a0b8f16ea8b0d4188a0a4504788348c2b12171b054d82dac3dd60d0704838efc2586b1f1d0b05891642ea6157d05e587e72406b2b79133c8de642d361e9b05b587dac1176173b061a832d25bab08010f8e822643e321f9d05408875610563ed58b6982b4a5dab1d6b0bb5823ac43820b6b0fb5833ac2b1a171b045d8301c2e7617070ac4858bc113a30091c588798c1a7a0cb50fe6830d246ab0c010ae287714171e0d0f0b1789954148208eb1ad28b95619d617071c584995612e23f2105aa876242b1a2b789e2ac200418020af905fc85fe42e2a16f70fdb8bb942e320b19068c82e3c592a2a150eac858bc752a0a410b2082a042aa61d530ee985dcc2e5616b9146087c42752b089d0b758d6943dd60afb046e4b25610020c010f8e875f47b6217590fce8754c1796082b0bb985d4c2da616b90f5c82bcc15a61e11048185e0c15020acf0f3c859043b1a099105208968416612a1586008227477ca16410520875ac2dd60b6b0f75822ec15f608dd106082b3c151a20389df2c20043e3a0a810aa982b4c3aa616d304e9829cc105608610fce827a417b12ee58600822747eca171b064d82dac15d61d6b0fbd85aec148208dd05aa883046e0a16b49fb2c56243b1208f10bd88cd9442ca162e99b2c3004171215c50ee282e3c1a1e39658ff88a5962ce209711f80485961802089d151283114171e1ff115528819411ba0cfb057d833ac3dd6386584cd85bac4cf20a409032c30046b4a0a4105aa825c4138238e9068782764160a35d10b394d6962ac61d6b04758c02416d60ceb06518301c2e0e0a130be18798a554b080105c487c742afa1d7d1ed887e743aa60bcb053985dcc2ea61fd305798c84418f20a790f67826442ca21fc10bc1856343db215b90b74878441a1e0b310b388206c744b27110f644a89610021f1d05058582c3c161d530ba98234c14e60bcb041985bcc64220c79053c859443f8208830eec8f7163afa1f9c96e2c30041712089d048c896144f0a2545057c82fe42ff216590b7b8596c3cb6095b05b587dac3dd6171b045d85dac3d3608fb0f9d856243b120a41046e82d5414e23f050b5a87b242b1a363892a2c227476d228d10fdb8237413f22a050ae287714171e0d0f0b178c1142e360a9b05b587bac1a0e090712824c116180215890ec487d1412e2280893c2cae1451a2321895c2c2fe42ff216590f2d87dac11f6321892c2c3004113a08a10550856242e360c9b054d82dac15d61eeb0fbd8341c2d760907046e8941415f20bf90b7b8c8647e0b20c1055a8dc16159e088d0ac68240c3d9e32110b41833cc68b216429282ceda43f6e09f91502877141a1e162f11e08e2c414461e629502c30043e3a089d1d5c825f42afa1d7d0fce858bc3b960bcb04158754c2ea616d3056582bcc2c160ad304568c1e471f208a10550856242e360c9b054d82dac15d61eeb0fbd8341c2d760907046e8e2c4196a0d3d0f314e3e618023c791dbc829043ad6300905b587d1450f13b7990308fc8256f3171b064d82a6c16d60aeb0f7582cec1a0e16bb04838e2c4196a16631b3cc5a8c1869267985c4856243b121ff1053887b2278f30b8f0f2c831142cb608f11c784a1e62e361588983cc20041802089d0b3e8c02443720a410b208fc841502158d0f678c8442dee085905c7877c4188921b9862c8a8842dee158d190887b3a75732bd9040d8286c16d60ceb0eb585a6c16761f7b044d82aec6e7120b984ec85ae45e7333310b394dce664323061060082e24113a15890ec48228414823f210ae0829c42b1a0cb50f64879f46c730809061a498e6171215630644825c414e20a050f6482b141352179304d14a0e63bb23ee904ec480e63e3a090314608e6442e5609e91ee84af6618020b890f8e822745ac222191f0c8ea643bb209d917cc87cf410ba1e7d14ac822c419622f090eb5823ac43820b6b067585cb41a7608bb04cd822d43d821f551e4082a443d9e1ec904f485d443f3a16f705e58e124642129598400876342b1a0acf0f6788fa410422459062282e3c10b216f713b08c84268b31d530b95491661416160b0ea985d4c2e560bcb10884be6662c23b989bccc58241a5a15889dccc2e2411620cb11784878442ed608eb0fb5833ac3cb6099b0b2c85d443d920a911a7482b3a75331f1d0539879cc3aa608d30ee5822ac3c8609431eb08c2663e0608830f6785bdc6e33158d138cc234411613b19840082ea42fca170b04458754c11a615530f398776462331da10fd082a027c333219057d8a3443dd60b350b758bc22643323c10b1748866180217c10b90822c43b1a158d056787b3c47d209d90539879cc3aa608d30ee5822ac422123e984008bba442221dcb04158754c2da60a7305698f3a27dd30d4105404bba61002172b04558754c11a615530f398f3a615020d410eec4d3a612062b3114604e3a65e6216e90687825c43b12) (ReplayFast.packedGroup 6 0xc010fc6830d415ea3f9316a9878443d8216b50f4682bbc1206086d17a9c5c74159616cb0ea985d4c17160a4b0ada879d25aa708010f8e8814c2d6a0bc10f4687fa415de0b770abe875f416221f9d0ee5820ac3aa616d3061982b4c17a21fd11829c7f0415012053993182e227f270c0105c482814632616b504aa87b0415de086d0b8e8c18c14521ec91ebe8227a63270801060087c74146a1e8d1e89878442d822e830b1c82ddc2afa1d7d0fce8772c2f96082b0ea98234c2da60c3304d982b4c17a233138f248564415013d1385c482f04622609a317098eff43d9131138562858547c271663044f4b84e171209a3180985d343e9a082905d18e04c182a0b45051c82862702708c510818225260271fed0491825b44af92fe3860082e24156a0cb504468755412aa1dc10f608b0f42f1a0aef04368ad8c59c62763051487b24185227a30ff2828147afa09a305624b38e3e3a373d0ac682ddc17de157d0ebe85db446c61f9c9bb1cb0a43b95276385b385ea450c52b638b168cd8e2d46089e91b1c772c58521e1c96b1c2e2463fa0b670bd4857e42d1a344314518998c64c60cb49331c2e24774616b51931c2554587a0aef043689e8c3d920a291431c5c7460c70acb1031c754c7f4716b30f244be8e1596382904e549e8e134a0c289dd1c28d417820ae90ff482ddc5d460aef0f46830d4113e2f5d0b51858542cc52ea384008a3044006172b0455827943aa608d30aa9879cc150215a105ec4a28e18020b8905c187fb43d8216c1065a85ad46f861715060a878543f0a30230f118988c3d9216910fe482e342e9a09d50fc64988e17061fed1efe82e34186a15750ba687734179a09a91f8185b1260470b8913618598c67fa1ec89be1c2e242c723ac3136187b243aca3bfd1efe830d46c860a630b628588c438716590bc687de43d520a2c9361c5a4473f93ac385c482e0c3fda095317a185a442f921fc905c687e1413aa1e230fc685d325e870b890f6487594112a1e910aba87a34186a32430642823342f1a36430b62828b42cb21ea90fbc4d90e1a8a17cd05bc87b44135132438bc282b143c460bcd0ba64d10e18020b8905c187fb43d1e0a05168187b042d820cb50b5a8ba0c2c720b771cc187b2477fa09531f414e60e2d220aef055285ba440053e83957e82e225d070b8905c187fb42e2a0c15046282b145e0609a304ea85f34171a16910f64826a47e0715790f684bc0e17123bfd0f3185a8c3d9209230fc687f242e992d0386008d7f415d21dc1065a8f80c2d6921038bec828627c070b890ff68227c77fa1ec905528800c15de08f50b3687a342f1a0c350bf685a8c1459200384818a30416221f2b1998876e277fb1d6505628cff62d460c351efec20343fea09a89afec2f0412aa39fd9bf682bba53fb0cd304e54c7f65f7a30fd044f4fbf613b20c2105ec4dbf617123cfd167e8abf612921d6505d28225279fb17f9050c4b3f61a6209d10ab282de43d320a18987ec2e2452fa1ec9149e828147afa307d0b518598c2c2a0ac49ebec7554587a092312bec30a4122a1e6294bec75947cfa1ef91ade4f9f618020a05046282b142d46307d0eaa877041246373d0f31859642e2a17510fbc4c1f6196a16b50ac6830d25f7b0c0105c4822443d8216c10f6485ad46e7a1d651d5e4d6f618020b89149e87b243aca2abd0f6085b042d6a373d1d5ec563446b92abd8600894f412aa1dc1057782a346e7a0b771f9e8fc844fba0ab49f9ec56344e7a0bee9b9ec5fe42c71273d8aac8e0f43dca28c106558334c2eda09cb058e494f62d6a158d17ae4a4f63fda09a50448830a4587a16b50ec68563412da2f5d0b11858543cc52c3d8ff68755412aa096c9c1ec30043aca23dd0b5a8fc84156a1ec113eec5c54166216630fa88d9e247bb08010446876342b1a0aef05f78f2b41502235d116e82fe42e2a16310b2c8598c2d46248c916ec34c41322175114608303c2e561683058c883763aa60cf304bc4bd76196a0bc1061a85a8c158a1685053148d7618021ec10498830c4196a1f7904d4830d42cb217cd0b624b976180215890ec48ea744c3a379d0520825c42b82090f0ec7880d44cf2158d0b4d8fe762d6a2f9d85b5822ea6f3b0b89044e875ac11d616eb05b5833ac3dd60c0704cd85c1c15f608dd16768bc3471621e6305118243a753b0c0105c487a3c72ca164e9e4ec30041712089d0ab18330c158616c3054f8563c129e2b1d0ac48e5943b112b1d860085c6c3e360a9b05b587dac3dd61d6b0eed8241c14820c6304b8824541709261d86008227447da171b05b5875ac3ef60a41046e88f042c7a1d8f12c0827bc151a37ed9460832ac19a6086d04e585c7247db0c010ac4876245dda0a4104b88243c3b1e26791f76c82c447812eed85c4823ac2dd60ceb0f758266c15f623c11676c553c3b1e1ff11c76c59c43d9128ed86008258c164a17250f9282294168e1f47050b8785c3dae15d70ea782d3c179e1fcf041787e245b8a2b8d04be8f1343f6e09f913968deb42b8a0b8f0b1788f043ef60cfb057d82dac19d61eeb0b8d8e1926f5b3bad185685622775b0c0104788c2b4735a0a410b7587bac15f632189cd6c58bc47820cfb1468833ac17f2099b0b7b899e4171e0d19151283112795b155305698754c2da6172b041588442615b171b05b58dcb27e5b0c01184082e226e5b1f7b190c49cb62f823e2d109682234191a1ecf05a8877546a9a334d05fc8db342ded212d98708a8b27c5b15c505c7858bc18123a2d927888f02545b0801044e8cb3417f216f71b6685624669a171b044d877541a6a0b6b067587b3c3ef60a1b0b418237416621e43066e878442e5625d10b5c8754c3dd22ecd8aa982a026d9b08f1060482e3c1a3226f49966c2e246a9a0d3519a685fc42c5e23c10fbd833ec16d60ceb040d85c6c13360d311f2087622669b15890b5085c6c16d61dea9aa6c3004113a35c1045882dac14361f7b06758237411360abb051e8562419421f349e26c5fe478223de1137087dec51a20b6b1ae087be43b1a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf304d987e2c16fe0b6b0ada825fc18b60c5f053f8586410fe1d9f0bdf876fc3d7e0cbf045f85cfc1a7e163f0fef8577c2dbe0cdf169382cc413222bbb066c85a7c3c921d5f053285d7c2fca1e790b9c87a7a5a4f3efb1f964d49e18021dc50ae28dbec113e097d1d3d822b42c823e9b05208ea743ad624910ec44f09e17120b510eea82c342f760b6b040d85c6c16620a911de387b224f8f206305394ef1e2fe2158919e3c22b4113d23c7860085a6c3d36099b05b587dac19d609bb0fdd823ac527636c7852082d44758f1dd505864ab1e10021f1d0ed487b943bca366b108085acc3d6609b3058c8754c2ea608d3053982bcc2f961dd904ec87f0413d238e104bc4951e10020b8904b18dbec7ff62b3b18838264410621f510f648d61c150221010aa982d4c3ea60a650ea985d4c11a6170b0b9582bcc3b5617e50f5285b8c15060a430f9c879e26b0f0963058c8d21c13b2382b05398754c2d660cf304d58792457760a65054185f94590f1ea50b714d21e18020ae90b7487a3c2ce2230705b5875ac148209550bba82f0470621dba9183c5c6c2bb60bfb0ec487e14115a172d0f114c41e18020b890ff682cc419220a911f96829043ad6176b05b587dac2e3609bb0abd87eec2e1a377b05864ffee10020b890be082d443baa0a81058687d4c2f7608d305b5826cc10360b310548887ee3d923efb8514879225df71fb90adc4dbee3b8a15c50b278227c115a30fb05a88775418120b0d0ac4892442f7530fb86008b9742e363d3b0f8d4ddee1552277b8ac485cb42c6a156d0eba48dee3e3a096304188aeec2eea1f83103582a0c172a1f9d0b71827a41386083c9d3dc25f410860c430f2f8597c3bfe0cff05bf825fc14fe087f0bdf876fc427609e111dd49eee15021ef10f844aeee13222c5a99ddc9aec171123bb85c48aaec16a21dd5058685eec3f760b6b0fb58206c3d363c81135dc21a414d21ec8955dc300417122b3b1e40821a414d23f2d0f6485a6c13360b6b0675826ec11d617751d9dc255414812b3b86008206c18363d3b85b587dac3ad615bb05208a4ee12aa0c910bba484ee10020c01058a8345417f217f9060782ddc5896089f0ee582f2c2f96082b0ea985d4c11a616d3053985c2c15e609b30fc582b4c6cd615b505408317c2f820b190f5f832fc117e173f069f8e36c148208e104aa832442eea15bb0fb5832ec115a16b49c6dc75ac2ed60b6b0fb585c6c13761e5b0fdd85964173e0a3f0bef8577c2dbe0cdf1f2d878c414621775049a82c327cb7225b1a2d877142b8a08ad0ac48ea743b11225b840087f0458b7306b04bc4d16e2d3e1ed90eaf82d7c2ebe1f5f046f82b7c13be1ddf041f824fc2f3e0d39059c85f943d3e17b904188267a53370c0110e08fc8414813e9b8600856242e361f1b044d8326c15360b6b0fb5833ac15d61eeb0eb587fac2d361f9b0b2d82b6c13b60bdb061d82cec18f61e7b05bd8201c13d617eb05cd8296c3bb6083b0add859ec3af617fb050d87b6c3c76087b0b4385d6c2d7609070520859043df22beb044682a3415de156f04aa85ad257d70c0105c487fb46ed609710560829c42ae209c10ae087b242ada0923047a828a415de090317b58250c61d62c4b05bb8227c2c7217150f314c3ae2f9608d31fb5c26cc3c912f6b903185caa6ed721ab0ab749dae12861e4305018780c6ad5236b8b198a7f42e392d6b846887de26ad71f1d04b18220c1506316b8fce85b8c2f9608d30ed54d9ae3b521e489335c76a474d71e491535c5acc13661db30ea98234c2da6172b0be585eac4f55306b85328792240d708830f818303c11a20bee93d5c7c7412c609430f218280c3c062dab8fce85c0c2dc525ab8fd685c7273570aa50b748e0ac2fc921ab860082e24776616050b278c12c3d1e09c515e5875543b821ec1161e8248c48960b770f2c827e44f960aa50b74894ac181e177905bc87f942d52352b861487b224a571fa5068c8e0ac2fca1da90bd48792416ce1eb31f90856341a62175305f78264415e6242b8b41825e27057170b04458754c11a61dcb0f398b12c13b127cb8b8a8798c113d2bcb865a85ad4199a1f8d061a8c1f43b46080d0f4682d9c15de17a90afc8eb2c2e2a3e129d65c2e246e960bc11225879642ef228cb0672825243d2128cb85c48f7f43d921fc910a58227a6e970ae9050c828e412b20aa5048182c443ef21db90bd287dcc2fca17530f854852e14c6174d04914b92e58962dd10b854992e15da1e489d25c754c2ea615730fb9878e42d712c4b8f8e855f47b89244b8b1c830e43bf209589825c30041712350b0f6085b04196a16b50bc285614194a1e15048a87f942f9216390f6482ddc3cb23dfd0f7c8571416f20bef061a8303c3f4a0d190b418bc2c16ce17a9042885f9412f23f110b854bc2e3fda1d8d0618875b4135217cd0ee68598c2e9a1e229a85cf3cc196a16b505e08223415d21fe905bb8796413f2320b06668c1f264170b670bd48a02c186a2d530f468ba8c15dd280b85c187fb413aa0b8d047a8227c17121fed157985e342ada094904d285fb42da20b85051682e8c6de60c150bbc833926de70b83044a833e43ff12af38b1187d34179a2b1c9e79c300417120b950eaa825543b822c3d0bc682bbc2f0a158513d1821b4151a1e23065287854122a1fe50f64858e42cc60b770f2c8768c3df209030ae282de4181e1fa5103982d9c2f520b110bf2825d43e1630738ba98292a40e70b8906988fc843d520a3506164eece18020b8916b18bf8c5a662fbd15598227c527a1ec90eb2894f43b820a351ce982cc43ea20c349559c3004140a20b30ee0828d46e7a3f21060a82fe42cb208c49059c2e0c3fda16b5183e82f042b1a36fd0b0a8254c2d460ac49699c2d9c2f5215f90b468eb4c13aa363305028cd8c62253633860087fb47fa6089f0b518598c14c616150b118bd742f1a1dc105168e74c2fd93fd3860082e2417061fed0f6085b042d6a0b8d0b4887b243aca089f1ce9c2e242d461663053185b142e2a16230b1c8870a75a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176d058e4bbfe12c6171d058e831b415da0ced117fc79242dc62cff8ed985b4c2f5524ff988c8200271ff37af1557881bc65de33df058a85c5418023f3f05bb85fe43bf20b6706078eefc159609cb0ea98334c2aa61633065589dac12fa089f04568be7c12aa347f1fdf85c6a68ff15890ec4830044d3e1f7504dd8fefe16d61d6b0bdd89afc14813bbf86008815c137615bb05b587dac3ad61f1b065d888fc3aa6172b13b5825f4597d36bf9a0085f2a4d7f08010be082a043c820bd104c88ceda597f089f045685624156a16b506508ecea417f1e4105404fcfe53be3c5f05b382fe4181e2257102b826ec2b761dbb05b587dac19d6169b060d87c6c140e1ffb05988b0fc4ed6172b0ea9888fe2d663c3f926f87922587f0b8904be8227c115a1e630ac487624124608a91c764df7e11060a831defc7e74100616e299efcd47c493e0b6718af8cb7c16ee3c5f14efc554c3ea60ad30ea98234c2da6172b0ed5820ac60ad32df91af8937c40c6172b1c6f8792249bf08ed058e4e37e13661db3046985b4c2f9617ab122f4dd7e2f5616e293afc258c2d6609ab101b8792246bf0acb04e58754c19a61dcb04d5832ac48bd315f85c487fb43f520c690f6485a6c16d609bb0abd855b43ee93c5f8400856842f420a80922fc9eac12fa089f04568ae7c12aa2f9f8bba85ad42b761f6b065d4ae7e1802372f0ac4876244d3e1f7504dd856ec16d61f6b0eb5832ec14820ca1055a49a7e18020b89125782f2416d61d6b0b4d8d27e62220a40924fc57442cd20cb1060d8acec3ed617c10add87dd43f5a171d112b87b2c14c208d30ae94d47e100225ef1ef782d9c77de0acb0ea985acc403e0cb1060d8acec3ed617c10add82a043eea1fa10fd682ddc6b9e1e48900fc853c67761f750b4d82dac13753bef902b8e5bc1376271119dd4f7be10020ba104d082a024bdf09630aa987d4c3aa608d30565826cc3b56171d058e8c0dc3c9132ef8b2a85dd4137615bb05b587dac3ad6169b0f8d832ec5edd3f6f8ea98bb325edf0b890b9687cd446de2b6f8fd4831a43d91236f8600856243b120ca10ab88290272df080104b18815c2e3a0b1d0add831b43ed60c1b065882d9c174209a10540884043ea616ed0469876ac2dc5206f84928227a7f5f0c6d0f4985b8a6f5f17a91b3582d9c2d6609b30ed98754c11a616d30b9585f2c2f5626af13d5825f4113e09251a2749abe2ff2305705bb4aabe771e17750fba859543f5a242f1431492be17121fed0b8d855ec2ada0c6905e4876226e5f0c010b8d8326c16d60aeb0eb585d6c2d760a41051c82a841569292f8fb587c6a625f0801044487c243f620cf10540498be156a314f05864a8be157a0cbd0ae6488be15961d530ee58b12c436d242f99a782d9c429e23cf068a88eec17de0aed068e8895c16ee1e25044f48f3e6b9e0b77112b85c726b9f17f911dd832c417de0a1b159d82bb419d60d1d05ad82b2c13961d530669833cc3b9609ab065589eac12fa2a4f051c8593c1232099904328303c14a2242a99a7c5c74469f080105658272c3aa60cd30aa9858cc5c6d314f97ce85eea429f1fed05348ceec2ada169b05b5855ea549f0a1b159d833ac3b320b5b051c4d13e115a16691c27ca8845335284f85658272c409f1d5306698772c13560cab13d54ee3e171209bb0add876ec16d61f6b0675875ac2d360adb0bdd82dec18361f1b0ead832ec140e1ffb150782d9c67760cb1068a82fe42ff20c0f05bb8d83c14520a650f648b43c3aa61dcb16258f55c621e089e9687c5c2c113e310f0bf282a94421d310f8ee28843e3d1e08ad1707c59c43b11360f91ab8e83a4c1f08a90ac44e83e5ed6276a9507cd35c77ae0b771afb8a3dc3fda17d10fe8826441222210105c88764417de0c0f058685c3413aa1df905f685d943ef135f78ff6828a443ee17d104c88bdda43ef0c010619878cc3aa616d304d582aac4f56097d044f8789446ee08ad187b828e251ef206306194c3de156a16b505508ecea5eef1f9105f782c342e1a09d505f64cdde12fa27aa91bbc2c542e2a1df906078b9dc2fa21fd10ec885e4412222100973bc2e2418661e330ea985b4c2d660aab0f2489dac1452097d0f648227c115a1d890f31859c43ce2092293dbc26443ef20c0f19dbc2144758e0bee9edbc7a8413c20b670bd48e2da736f0c01057087584148121b78f8e87b2c139608d30669879cc19561dd905ec8250c3c8615bd05ee87e72716f080106008d35c77ae0b7705b085b8414821d6b05b5826ec7fae1d530aa985acc13562a37102b8272c19a616331dab4b8de2fa21fd10ac88e8de12220a80951bc258c3c221fd10b198792419a609cb0b8e82c74606f0c6d101bc5bb42dc53fd7861982b2c3fa21e11102b4ef5e10022c4b10eb8754c2aa616b304d589eac155616d318ebc78cc76ad21d78f8e830cc14e6172b0fe88250c3c860a03055c87e742b7a15d89a6bc20043b9617cb04158754c11a616d30619826cc15a63b578be887f441222331291abcc3ac58953d57840087c742aa61dcb04d589eac115608d30f3982f643bb21ee904f482a0419321f9c912bc2b2c13961d5306698772c13560cab182bcb12c4f55205792d587dd27f2f088d064682a342d1a0bef0577855bc16ce23c719dd8278410021f1d11dd878541a2a0bf90bfc8303c16ee3d170af2877946cd616b304d98754c11a60a730bb985f2c58962ac70f748276417b217190f2087e74462f0a030edc4f45e18020b891e138acec6a4e216712a3859043dd20a410eb585dac16d61f6b0b8d8316c2bb609bb0abd87eec2ef6161919f382cc42e1a0b0d05488fcb415521fed13bd4cf9e17121fed041887d442eea1f750f6482e54179222e704ec834642c9e37990ec482fb42c6a090c9173c7c7414e616730f398754c2ea608d30b59833cc3b9609ab05158222c3c92237b053285c642fca1f9d05528280c107a1e8f0f6187e1242cf0c0104218310c74f62c4b0f2f8597c2c821ee90ee582f2c2f961dff05208754c2ea608d3067f875ac2e16) (ReplayFast.packedGroup 6 0x9750ba085532bea30801053a87d043ce97751840085f8418221e74a3a8c5fe42cd223b11b9e5ad462ac61d6b047582dac19d60c070b838284c71626d90a6a8c2a8c75297551a6508590aaaa31df937c85954618020ce10ab082902b2a30a3906919564292a316b32b289454612c616b30ed98754c2da6172b0bd592942eca3176d2428559463aa616031d98519462fd2083cbd28c2c7419da7d60b528c754c2cd54a518f219c946190616e2a928c93fc17b16251b6288b12ca2220c833eb05b1463e3a4b91064187c0c2f067050a228c300417121db105d88262290a3086d068e5c146cf221edd2a508754c1896086d26505be463d320a38a7c8c2a943d7177918b3e82372af23171104dc59e463e3a1f9d05be8772c3aa61e2aa5c8c21b41a3a0aed270858e4614a60a12a1c8c20dc2bc209a6aec8c308c16996d918fe18798a9b231f070f758566aab23155b2df085d6a8b2309dd04dc5e646159609cb0ea98334c2d661e4b0ee5826ac195616433b209a2829d2308010f8e8258c19061f030bc199c44159616cb04e58754c2ea60cd30aa985acc17661dcb04d58292c10d61633065587e742dc66021053683444ec8251e1054085f443c9266c10572820843e51671184b195444a9421d5306198312c2e56581105369c1842dc61f9105e89e5041a2265c0aa88c772c2f961d530469826cc3b56764137f090042a2231dcb0be58754c11a6172b0ed5976829c23176d30305d8463b1a344eab08cb12c11ed6611860082274418216b5055a8237412aa17d5052058846b6420bd0a108c284c716208a30b315b04619560cd304e594f82a8232c4b10ea8f17a88231e63061182372b0231f1d38b08590c14ea1f030f6e87e7280230963068e829b4eb416fe186198312c15960bd12a6087c0c2f0666c0adf0c2dac15d60d070f038efc2a7c30b1d05768bdaa87c309c306895f78617b617db05b587dac2c760b0718d85978619da16e2a2f0c2a0c2cca1e78acf0c7634196169e1b0008258a93c333bb14705c786115a6f60a8f0c7c7410067a6104a15fb8612c6172b35708754c14da56e184d585b8acdc3366b058e51b863aa67ae185658937ab5c30c0505825ab862e560cab0ea98334c2d6609cb3e70cd9ac2e395ce18f8e8312c1596171d05f28d9ac136615b304698334c2f96084b0fce856d418060a752fb0c7b7412856f618b37823443bed7761ac3085a6aaec30be51b3594d843c857b6184b182c943e4a08a519848a1a2a6c334590b5958d863aa60acb1f7f5f586163a171d05769c1829ac31f1d05f28d9ac2c861e4304d982b7411a617cb0fce5c5861596172b068e85bd42c857e618f8e8258c2c860c830f8185b8ce0c21f9d3d30c5b741a255a618ea982b2c16394a618f8e82b2c2d961d530ba98772c14961f9d0601879d2e8c31e75183985b2ac8c32c290b8e5118614820c19046e5618616d60c06b430c77843dc21666b830c258c14da22feb030c7c741a3a1e490b5987acc3aa617530f1585cac12961643056e85ed416fa0abd04fa54e863e3a1e4b0ee59f90413e95da184b18590c2c0675a1ac5085b8aab430aef2d50966845dfd79a184da827d2b3431f1d05658272c3aa60cd30b5982e2c3c961dcb0655826d42c860add0fce82af44c9609f4ad50c7bd4163a0acb0ea99728416ce1f911fd15f28618da16e2ae50c55bc3b1a4a40a650c34742dea0a74aa50df70412c564a18669829aa89430cbd0ec95e2862eda0d1cac50c33b4163968a18f8e8258c15ba16030fce85b8c157a0ced0bfa5bc868e420bd10b198334c13962efea390d64845dfe5b21840082b2c13961d5306698554c17161e4b0b19826d42fa21e410540828842bea0aed1fd15648610021f1d04b191f041a220acb0b6587b2c13961d530ba98234c19a615530b5982ecc3c9609ab0435824ac2c660a810f2485f4410420a21057687ca42bea17f505728264c10ea1fb50f8185b8c9c820d12b010c7c7412c61f03064185e0c3f3a16e30f6e829b412e947c184b183444ae8254c10f818320c2f0665c10ea99f7062d6609ab0f2485b8c15da0a6d068e597061002096304e9830cc189617d1063082884cd820d1d053687ed42dc615f50ad585d4c129566c18f8e8258c15da16f50f24826cc3b6608d30b6985f2c2f561f9d0b7187b7414da0a74aa60c258cde820ced0576879242d661db30ea985b4c2e5617ab0b218580c2dc56f41868e831d43f6a4340aba0c258cf2826d4105768347414da0c750fda85b8c190643418b2182fd4ea02172ab6a0c7924420216b304d08754c186617d0bca0c26ac3b561d530469830cc3ea63def0be8505063d4a1eb8bf20c2af43f395e418ed987922dc8308090ac4539062dba0b7cbb20c7e443c9156418f8e8258c3c8609430f818320c77bd4a419edb8e3fc3c22206f3fc085ea46cd60b670b59826cc3b661d53046985b4c2e5617cb0bd589eac4d5e097d1a278227aff030801210082b2c13961d5306698554c2d660b8b0f258772c135616330655826d4ab021641064882a0416ce70010fe85560618020b893340829043ad608eb05b5833ac2e36099b3740827243f521ec8b740c2e24678e1d890ae4887eacd03470119e39320415221e4905b389eac17a21f9104be8264417de1dd513175320618020b893c8099c0411aa1f210650877542b120bef0b8d85db416d609f50b4d9b8042d061ec90bb28303ace033377055a51c06171209c9050a82c542cd21fa905b387b2417a21e9b0fb585b6c3f7627b6ba80c754c3c955501850d8562419d6089abc80c3004171208bb0b5d82dac15d61d6b0b4d8326c52220a40b700c300417121fed0eb585a6c3f360b7b052087b2419420bd50eea877b41351420184b185c74a0020b1cb600cf17c980315530fa982b4c3aa608d30b6985cac3b56082b13d55c0063f820bd0a800c31b4c00308ed0fb688bfa7fff0c0104aa82b044fff16b50ec485aec15d60c9a91ffc754c19a609cb1cff85c724bff312f0f244e7fe18da275f058e4c7fe117621ff9cd0829027dff)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f92ad4509a63d92169b04cd8566c16d60ceb0f758301c19f61f071c588798c18461fc333d4541a6113a171b054d957c416d61eeb061187f0c3ef667a9bf84823728f531e2105405eea615961ecb04e58754c11a60cd30695879cc19565da98eec8790c10f21e82bad4d4aa48b5155a9a654875bacb5364610b59516a6518271290b95566a619a6172904e583472e35308013b8485f4416521591068e82a0415961d530aa955aa619160a8b066985b4c2c6615cb0be882ca41a3952a99460832ac19a609cb04369b2a611da0d1ca654c56343dfa344eaa54c7754148164a9858c94ca289530c330b95922a42fa168a98669858ca91531ef50f215c2a610020acb04e58754c19a60bb30b1987ca417a20821105f59ca63e521d5305d95eca6115a1d6ead94c20043bb20d4104ec5cca6d512171ca994c7ba4150163298f658272c2b9608d3066985b4c3ce60cab0545914a617b20943065c85f92d2530d210540524a63c120a40b894c754c2d662ca0b094c5a8414814129b2d887e5414995e299f7e82002dc5378890ad4876a42f521ee50af29ff241286172b0ea985acc84520d272a68508a6100274290f80822043c4e5748ba14de0a419ce1ed7049b8d9aaf053080130148345c3a9e0d010b8089002c0535f4905e795d22ff9309632ee4834943e4a08a505a387d1c3c2e1ed70aeb8753c169e15cf05e787f3c105e59490fd35772610021f1d24e4825a43ad20b870673824dc6cd667d10b595272610026ac906638345c195e1daf068085c0448021d53062585cac89a2164306419c182d59352c90f138349cae9152c98f8e8258cbe920b430ba187d0c18ae2ca10b5987acc13661d530ba98234c18961d4b046587d4c1002086d2b7857d26ae921f97060f93122ee931d530b5955d26d6920b27052b820bc3c3e4c48b5a4c258ce4920d250f9282294168e1f470f0b8575c169e15cf0fd3965245f462da0bca4c790417b1594984be9c52410da5148b8a4c24942c5d5149af248772c3aa60acb35c4579265896162f0fdb8233c3dc217f911d8828e412323d08b524c282414814a498ea987eaae49340490f8e8258c155a16ad04d6956243c394c498f2485acc13661db324a88754c11a616d30b9587eac2f9617ab3f30501263e3a086d23c485db43c3a16cb34d892e24da11478997d19ae22f71317610b3082902d713176d0f0e52e262ea616dd04358344ac7131f610f3082902fb131ec926c88284adb130c010470825841481558997d185b2cd36217530f6e8292c14e9498984b18792c135616e30641833b417e95e89a4688b12c61114e898600822743bf21639051c8566413324460b544c79342d96175305a554a26159649090f6650a262d361ec8be44c590415015c8984ed82f6c140a0cc4ba44c30042dc20b610520512264c960b1cbc44c21b4e411588985e787c7c8611488995b782e22e11339b70b759f4249e114089b2f08258afe131563048387c1c84214f09ab8482272ee130d110fe855c263ad616eb35a88c02416d61eeb0b298228c180e0afb220850c26da127650be84c7bac15f623c0b684d842412c54d0984b185db47dfe0acb0ea98792c1356725104fa524263aa61f4ab884c2714a2130aa50bf258426159609cb0ea98334c13560cab38585d82619d6099b0f64598265e82089ca304c75ac14817a098f8c82c6412c96a098520855c43b117209840087c7412c677f104b4875a43dae0937065b9d944159616cb04e58754c2ea60cd304d587dcc195616430641905042dc56ff18588826e29fe3092504db5dfc6b9a2097d3ab896fc28fe3092504375efc6124a0c9eadf8c7c7412c65af10ece82d0c2e861f4306938315c93e16df18b11875c4ebe31d892af8c5c6c15360b6b0f758341c120e37b0a4f8d98c4100278a1056585b2c3aa617530aa987d2c169656f1bd78996c2cde316e927c851bc678be17d0bd78d834410015af1b1789e282d5e3292f0eed52bc619d60a1ab978c7784188d52f18ef08279ac5e31f1d04b182b2c2d9609cb0ae58754c2ea60cd30b69826ac1496086b065582a2c89a2164324689a6c419061edd053a87ad42dc667718f52947828ee30c01044e856543b2a0a770afb8213c196a55510f5d87bac3eb56d718ef0827842b4d7571840087c7412c61ec504f2991c42c021e0106809a9c4b4e208550ebe85b7413ba5ab104529e2842d9617530fb995e42b4e369b13c505a9c610021f1d04b182d0c3e861f950bb6834742d961753052582d2c81a16471aa98961c4cc6244d0ac38c7c7412c66bb105248349ceea20c4b05258592ceda21d530ba98334c2dba09ab0f95829ac91616bb1a858820043e3a09630ba187d0c18ae78a105658754c2aa61f4b32d8c2a042eda0ad50566566c612e20a40b4d8c7c74159609cb0ea98334c3b960cab256857ac612c6172b0f958754c2ea609ab04358344c2dc55ab1a158829d4149617530b6588684d8a142b184b187ad4e2c262510ea985b2c139609ab0ba98334c10d60cab2458c344ce16372510b21542c63e3a09630b8e82b2c2d9609cb0ea985d4c19a61dcb04d582d2c10d60cab16258590c19061f0333c887b742dba51e1052687ab42dc5553184008258c1a4a08a505a387d1c142e1e170aeb8753c169e15cf0fe78233c87a20a812d18998c6149617530b659e282b4631f1d2c18829d4e2c21d530ee58b12c2eda0d1d04e58334c195616430f8199e4413ba52d0ac18c7c743dba47d105da858bcdfa216d93ce8877843f6d6fd18f8e997443f3a1dcb33e8c754c55e147d18f8e879d4e2c21d530ee587e743e062b310b2150f462aa60ad30ea985b4c1896172b041596042cba31f033e688590af3a30ae90b6c87edccf2247510f8185b543f4e164305c885cacea021df4bb68c7c7418960a4b0ea985d4c3b961f2b2568c7e743e061642a968d0b44576216caa168dd544f9a32bb10f955734612860cab06698272cf14154d1862b8b282c9a309c30fce5134610021f1d054a87a5414e948d184b182c942e4a17e4b068c7e5481a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab0fe982bcc129608cb0be58212c2f562c4b04da9fa14830a080104569b5c418de089f047b8207c11ce0a9f0aab8329c2e3e1e2f04f7858942ff228e1040d8286c16d60ceb0eb587dec16b64e89051c918143c1d41858456856dafd0b550504b157a1612c609c70697824bc2ade083704b78571c199e0a6f0feb8225c16de0c97283c825f4f80a15a90ed485ea43dca0be51b358599c2d661eb304d9856cc3b661d530ba98234c19a616d3056585cac3f561fd305798252c119617cb042585eac589609b50bb7859dc124a68610bfc9a414aa0b176d27dc878749ac20c6d39285a4161002166f14708206c14360b6b0675875ac3ef60b5b2744828e43bee4605848c967e412f24d610b21859443c06162134f09a9e2f80b45b9253c859bc84020acb0b658754c2ea61dcb04d5859ac10d62c4b0b3b858943df21f1d04b191be42cce68610b3485fe451c2081b050d82dac19d61d6b0fbd82d6c9d121df738dc9b7e6b3f216430f0182b742dc61f9d0b3291282b3f31f1d04b185e0c117a0a830fce85b8c2dba0c6d0f528344a9df31e0328f08590c117a1f9ca37cc20043e3a096329bc9f2e4159616cb04e58754c2ea60cd30aa985acc176615730fa5826ac3ee616330b7187db48ef21783045e82a0c2d2609930fce878e413ba09b90488956e28ef31f1d0b2182b743f3a6a792bdc87922a6f31f1d04b18758c18da171d056585b2c13961d530ba98334c2aa616b305d987d2c1a56086b0b198792411da57b9353c87e7415ba51e10b2182b943d0617910f945a9e6545e1f1ca53cc7c747dfe176d056585b2c3aa6175305c58792c3b96086b04da93ee43f3a0add0f7c9b42418da6770a83cdaee418da6ae13ddc94ee42e396fb9840190f829f731f03066a827d2af7316290f149c2a42fa17bb985f28780c12856bb9b9dc82f944cd573b9be5c94ee63df2284eb1dcc5cac47fe0caabedcc571c3bee0c4f0b3b99544aaa155b98540946e43c9145b98b95832ac3aa60cd304e5888fae37308ed1fd1546e6100209f10f94824842b995eb98f8e877742bba0a4cbb5cc558c17b60d07198682b12f57324310b8356ae6509e4200b55cc2274abe272b984118288ccf5162b984e29b2e285730cb312ff5f2e6d3c20b1cae5cc23b440c56cb98aab9ac64182d74b9b8d487922a97317410540592e6167a7790a25cc258c2e3a3faf058e5a2e616d615daa45cc5954e3b170b984008d35cb67227ab04d5876ac2f561d53046985b4c18661f530ed98ed5ab67308010b9582aac3aa616d30aa985acc63ad7d398f8e8258c3f3a78d90ee587a4cb4c165398f3e823728a736af10ac25e4e63baa0b5113e05a4e61806160316d55c4e6bc520a80a89cc2dac3ed6169b060d938e2bc733cc10ac45b8e616461d92a71cc7b24ec731f510458558e63aa60c32b31cdc8e4947146398f8e824bc714236bf0fce528e6124a7098b91cc2494e1115239853e82372c47308e50509508e62bea0d1d16148792ad8731563068382a1cc72154398fd285f92c87309d50f4687cd2f073089d0ab1857f43bfa0bfd0bfe831743dc65ca105b357f6618020b890eb585a6c3f360a41394c87b22f7b37ad90b5956f663bb215bd0f2152f66ecb216e2b9ecc57142a9d53d9859487922c7b30acb34ec888bafbb323c1055a577663b8a15c5048753766113a156305c18330c15860a5d04fe8298ad3b31d530aa98f17ae3b31e8d0b5a547663d1a4a40b0ecc3004e112709911e087dec15f60b6b0f7585c6c2dd66a08bd6cc754c14e55ad98bb3923643add4ad9840085acc3d6609b30ea985d4c11a61f33068587d4cf4120a81046082222f1b31f1d18b58258ad1b308d30be5523662cd209e1342c543663b1a09e10ec4832c495e2089ab7acc22c4156a3eed19dd55d66180221c104588206c14360b6b067585a6c113663598ac4899e4fab30c0905205756617121e890b8d87c6c16d61f6b0b4d82e6c6a5559598f8e8258c3b9609ab0b7192344bd12088b05ee8234c3ce60bd8bb2cc754c135556598f8e8258c3d3a1763262c8b2842d661eb30ea985d4ca0b20b2b0b3987cacbb514c5984769e164c6520b1cb22cc5ba4154a1704bc2cdeea42e520b1cb42cd6ba42dde7d99214c5416614e6170b0b95914a2ff330c0105c487dec19f60afb05b5833ac3dd6171b04cd85bac3b121589040482824efd21ec8beccd66642eda1d6f11e087dec16d6171b22ccc562411e24a98acccc75bc47821f7b05b585c6c2b1208f1354c97a66594216b30f598754c2ea6168b0ea58762c11965218b54cc23b495335289058e5ca662fe20cd104d458a661a320a44a14cd4fa42fde6519364cc23b4163a0acb0ea987d2c3d9a08f10af885624d6321e4eb84cc30041712089d2784941a43b1215890ab8879c4148217f1213451c66e2520bf2bd8cc300452ca0b88b58cc22742e360a9b05b587bac3ef60d0704838e2c42cc62f0d055182372ca33089d0eb787a34594216b30f598754c2ea6168b0ea58762c119652190b8d8326c16d60aeb0fbd85aec156a16b50aea8795411b952198400876242b1217b1047882534139a0a55050087b52c833089d0b8d8326c15360b6b057587bac3ef60d070b5d8241c156a2f0d0aea82372efd30a71052055fa61712081b050d82dac19d6169b044d9cfa65c1e1ec8a9f4d3ba415da3eff0eb782b2c13961d53066987d2c2c661ecd0566823c42c5208d50ac485f44193617670575876342d760ab4a774cb284c6c216b2ab74c20043fa217d105c88e8dab5d364e9043682004f1420acb0b658754c2ea615530fa582d2c825174e9b89482b2aa9d317510458593a62fde75a904be821b4e1d248e9b2d48b282e1d353692db485d9ceed217e5054585b4c2b966ca8bbb4c2994141e0bf90eb785634689d5b69b8d495aa42c6659a90bf254da615ca4a690bbb875bc46d671a90bb385634689e090305fc8283ce2d217530b659b2a2e2d3080105a985e2c149615b52fa8879d415021739045c82c6418a21ed9063c8fc4414e54a6991b59c6a42ece) (ReplayFast.packedGroup 6 0x52f5856382c5c85eb366b3ca25f3d69d6a089cae7ad7dd415621d8705738585c162e1d970fcb8295c12ae09e7044b85f9ca5e21e253fbac22b49ae95f75bbba824942c4a08f6bbbadd5d417c215870bc385d1c158e0c270f1382c9c138e08a706238791cd48a1de126bad8ed4c5697575860082e24113a7fb50bb487da4108e1ee70eeb85cdc116e1eb705ab820dc2b6e0cd720c2877841872155b05ad85d6c16d60ceb057585a6c1a0e1e3b064d8781c911238b10ac4876243cc616710f4287b24195208950bfc8269c2f526f3538ea5fed6de6a6a34afdac22742ac615fd0efe82ff42ffa0c5d0f718778c15de5ca105b385ea4c46963b5844e87c54162a48890b4d8266c16d60ceb0aad8301c19f61639051c8598cc9721e62a8dac227410ee0a47047b82ddc176e4eb5b15a87c549112169b04cd8566c16d60ceb0f758301c19f649d4b15adff54716275d52dea822742e360c0729ea8798c1336159b05118208c19d61eeb067d99ea2c16b08eb172a9d752fe6b0ccf3e02829bade6b47e532a253cd618020b89044e856543b2a1ec70f8b87d3c1a5e1eaf0ad7831bc2f02155d053b87c3ccb8a0cb5045d85aec3d760b6b057587bac2d36165b06838326c3c0e1f5b24448e2c42b121d890f31859c4130a1ec90ff88912ad46b62d50bd49c752e46b1f770ef082dbac46b089d0ab1857f43bfa0bfd0bfe8304c18ba1ee30ef1920d415dd58358f298208c3cc548358ab7929043d1a0bef2ad09bc82ffab0d070b8387c1c16d60ceb0f7585c6c11d6159b29ea56f5616d6169b0fbd9a154a7ab0c0105c4856243b1209710b388d27a9bab08a1061c5d756113a1d6b0b7582dac3dd60c07057d92756e5721e62b8ead16e49e4a7945058e82b2c2d9609cb0ea985d4c19a615530ab982e2c3c9609ab0b35821ac2c6651c4b16ac3004113a7855286a9a5542c4e17970f578287c1a3e0cef04b785c7c3ace5b550ebb543561802089d04638245c3e9e17cf051785b3c199e1e2f043b8219cb6ab08ad0bfc859a43b1a2a211f90829043ad616eb05b587bac2ab608bb057d828e441826539055a5a5561712089d29ca87c54162a16690fd4831a4130e16a705b38239c14ce15a70b3382e9c3ece1ec9045685a6c13360b6b06758556c180e0cfb0b1c828e42cc608193bc85e156d0c26d710b3b5a15615361eeb355c5c1563e3a09630f018280c2dc66791055e9a9943cd6156b0ba98334c2f16154b3cd05ae562ff24ca93b0887dbaa72b58952aca826ac2f561d530b6982b2c3b6666e0aacac30041712089d2e7291f948e2a5d2522dc856543b2a1ec70f8b834bc2e5e0a77053382b2c2d960cb50bfc8763462421d530ba9822ec15760a910b35821ac16d60ceb36a285a6c143615f72a7487b22b12b1dcb0be58754c11a60acb04d999b82812b1f270f2b87bbc3eee1f6705b782a7cce2b17f93b0851c5610021f1d04b1973948fca45b927929e514163a0acb0b6587b2c2b965be50ea985d4c11a616d30b5982ecc18e609f305058562c3e9609ab0b3582f4c1696086b048582a2c100a6d45367299e4415ba09dd3f528590c1372482504f282b943e226d090b71828042d260a990f6a829142b9a08f124f287c9c3cae1eef0b0787ddc3ece0b6f054f877e4ec2147e59b359ef9659fe4c64adf2c2b2c2d961d530ba9855cc1356166b04359b5143c716de5842b87f9c2aae44510b8d82a6c16d61eeb0fbd9aae293cb15890b8d8326c15360b6b057587bac3ad61f7b0bad90b948ee272e520728215c3fce6ab90aab5cb96124e0ca7355c8251a85cb0d2f064b9f6e2b9cb66252f425b3963e3a58e504b15d3963e3a096305529fa943f3a58e5845e8590c3c0670e58b719a994c1cb1e650f2450396100a080105c487c7412c61e4905149c994194a09e5057287a942dc66a650fce82b742dba09dd0f6e8590c137216930f0887c44a3721741054c87b543a9a0a450ae687eb411e215892eac85c6c16d6169b0f64859c43b1e090f0f479ac62d4cb1f1d045e91282e4cb1f1d3f5287e74d4f21e290af885f142fc94c658f8e876a4175217a90f72857946cd616b30f59826cc2b661d530ba98234c19a61dd3049985dcc18961d4b0565878ac2e561fab0b998232c3cd617cb05b998294ed4a27ab32d2830749df269e0b2d2c7c7412c61e1d063685b8cda8a1e393f5287e74117a6e38bf52c7c7415ba09dd0f5c53a96f0720aeebb52c20043e3a0963054a85a54132a0d010b8082a74133a74a50b6687874dc4a0bf12652c5c8cf94174a5860e9a7843c060943226887c443b7250a50b7482df2a14b0c710b265829610021f1d04b4875a4120222d0a792c5dcc3ee61d530ba985b2c447d7b258f018344ab64b08d304768fdaa964b0b890b8d8766c2d1227a30ff887b22ba4b414504b15b4963e3a09ab0ad5876ac3aa61753046985cac119617cb04a18790c14061f9d0f5e826f413996e25840087c742d2a099505665989612fa58253d12c22b410dd5a258bd49080415961ecb04e58754c11a60cd30fa58574c2c660c610be889004884b08ed0b1485b32b04b70250456826da904b1e0320a05c096dc8a7945162590614b48a6a452100916e4159616cb04e58754c2ea60cd30aa9855cc17161e4b04d5859ac3ee6086b0b1987be4f58a45c538e259716115a0c6ea2e2c258c2eda1f6d29bc85b8a938b08ad047b5c716f58a51c584da9b5143c721f1d237c93ee4add262110fce8774415ba4590bd62dd514163a0acb0b658272c3aa617530669826ac2cd6086b0655822b4dae2561106378227c11ce0a9f0aab8329c2e3e1e2f04f785fe42c4a16690ec69b5143c1e4b450458832c42ea21d511f9652d1610360a1b05b5833ac3ad61f7b05ad93a22da8b1f1d36fc8258aea8b08ad04ab9951684025cb905655e51612c61dcb0be58754c11a60acb0ed590516163a171d2f22c7db4f9416e458ad4876a42f521ee505f29a914948a5a4584568255ad48b08ad0453529166cd616b30f59826cc2b661db30ea985d4c11a60cd30b6982b2c2e56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab8b96ed0b74105e1e1f2d5c50b76d9ba15d7059b96ae2d9bb68dd06928773cb57154dd8f0b82e5cb57144ddb46e82d3c2d5e5ab8b46eddd74144e0c1f10d0888bc3b8a15c50b478293cd2ba1e6ebbaed0d74b571575d84b1829cc3ce61d53046987b2c1156171d058e942341285435d84b187d1c179e0b630fb19c9743b8a15c5068782e3c119e695dab2e8e6dcf9ea23c10fbd833ec16d60ceb0b8d8266cecbb48892656559762dd67d09305a519763f4e166904f08a3b42efa7cf4b92ec7c7491a2170b04458322c3aa608d306698772cb2b21e73065596f643f39585d8fbd8341c478237b0b82ec7c549112776106315017697b20acabfcec7c7412c61d9d05ce8350c168617430fa18230c11c60ce30b938315c2cae16b7061785ebc123e1f1f064e87a742ec65e6d27769c474ceda589d3df88327c3c9216b30f59826cc3aa617530469830cc1596172b059587d4c3c86171d058e85db43d0664ad0bb3859a410da1d6f11e0827843ef624912f4c51276478209e116485627614520c9f3df89b4743b8a098f047692a64163a08f111a785d9c2cd2731d0ac485c6c16d61f7b11e0875bae63b7af50b30875acf6320b6b0b8d87a22da3b1d6f11e0833ec15f60ceb0f758266c2dd648891cdb9a162e23b1ea1250e99db4193e7bf13e568f17c2ece1d6f0b3488f043ef60b6b0b8d823b48b314a1db6f69efc4ceda0c9f183182c7478023c5f0bb3875bc2cd223c10fbd833ec15f60b6b067587bac1036171b04cd85bac2eda15890ec4932b4a7aa17ef0f278263c2b1a3cc1322c82fe417e60a0f0ea987e9414166298b6f6c7b143b8a15c5064f8793cf6523c011e2f85d9c3ade166911e085df43ef6261d05b58302450f14eedb97687b143b8a0c9f04c79eca4e2da60b51cdb875bae5db70ed26768327cf7e27b290eb792364c5594ced864f9efc4f6523fa30ea982b2c163a5659225496b62e1db1ea13bb69efc4ceda3fa30ea982fcc82da0c9ebbb6d9db4f7e2476cb3b6deca4193d476d864f9eb843aa615531e2f85d9c2cd26c98b1b6d92a43bb1436d8400832cc3ce608890f8482f643bb208c13494515b62d661d53053982f6495b21dd8b8b6c7714193e7cf504c7505b6f9ea645904c7579b62eee16252b36877843add566dae569cab4193e7b293e7a8263cdf5a1df9050782a94d93248e904368b2842d661eb30ea985d4c2e16168b0ea582b2c3b1608cb1f7f94864d6321e4f04e2950e2df5b6c9939d6856243b1208f10bd892a642eda5e9904369cca2e75b171b11e8822742e360c9b054d957c416d60aeb0f758341c2eb609071c589a6b62c720a39325c8598aa35b15530fa98754c11a60acb04d982c7411da2ca0ab56c30044d12089ca356c754c11a616b30f658f0fa955b158d1c275cab6193e7b2931da58ab62ece234f126f5f2b68dc21552ae56c327c3dfa1d6ea656d8d64180174ad84e087862a95b0b650509592b610021fd1384687644746d68ad8aad82d6c16d60ceb0b4d8286c93c17f2d8ad28284abe5b0acb0f658754c11a615530b5990ae28e5b0a210f6a5ecb63ef60cfb3596c2dac19d6081b04cd92782c65b1d8d2196c30042ff215e1137087dec19f60afb05b5833ac3dd6081b04cd85bac6776512d86588f884dc59412d8af387bf42aad5e2d86589b8b619220a40a716c2e2447821f7b067d82dac19d6081b04cd9bd64e45b1f510f64548b6f79a0b88b116c2e24113a156305c185634959a08bb055d82dac19d6169b063d879ec2bf65dcd050d87b246776178d04f687d44105a08b1043e82e4c8b9947cd8648924a2f79b08bb055d82dac19d6169b050d87b2467767638bee6dd944186d5dcd85c485a6c2f761ec904f687d443e1945cd85fc8760af39b1de333665673617d20a80b4e6c2e0c19de1d8d39668595419761f6b0add859ec13f61d752ec88340acd9b089d05ae85d74124e0857275252b362b1a72f4b966c76342caa16b4b166c3004113a17f91b9e9b33614720b990ecc91182a99b09ab0ed58754c11a60bf30af996b82919b0bf90ebc5c33615d20884a866dc1542c8560cd8ec187c32819b089d05ae85d74124e7b4ca7a6c2e242d361f9b04d487b228e9b38b104315ed3610ae5fb4ada6c7c742c8608bd04a15cd36e5e26d4ca9a6cb12cfa9a168d3ca25f536da9a09e10f435b5368c9a0acb04e58754c19a616b30ac587d2c3b9616330f248b12cdae2708d3b2082ca42c5215911cdb8c0241a464f0ca326da934dae2168d21005a93658961dcb05e585f2c3aa61753046985c2c3cd609b30ed587924911a79450b468210c103a7f8d0ee28e6dcc16a09e105d35fe3612c6528d04b182b94122616e30ec98348c601239b6adc6d40348e1a176f0eb78233c125e156f041b879bc199e1fd7044b8b12c3b960bcb0be58754c2ea608d30b8582b2c3cd609b30ed582494b51a1dc50447982d4f5ea16670b469c7d2b51b096327fa92234851a528d8bf287994f941428d84b182b94122616e30b7691bd42d1a08430b338764cf5ea0d2318045223611da091cb846c5a342fa1508d8f0989d7ac11b16290ac8952e416115f0d84b1920942dc54f0d8ae69a9e43da9570d8be596c94b129470d8b3b875bc961a6860b586c7b843f4d4b0d8b468271c2c4a0897040087c74841a1e690ab482da43dae09d7049b87cdccaa208eb04db833ac6012170706918e2c484020acb04e58754c19a616b30505858cc2fa21e490694858a4128a4d51056b508363cde08cf041b824bc2ade7f352a06d080410da0acb04e58754c19a616b30b199d2e2a01b1da90bd493fd4dfe97ff58eab87b843d4d6ff5b430859da9feb1d7d0abe875bc138e1fd7044b918e2b7eb4bf505b75afd6c7120c00a5fadb7d43eee74890eb582dac180e0a63054f5b7d658960a9f05318301c16d61d6b36c48d35c3ecd69f58f84824a43c9171f5a97a96bd4bdea17470b0b90bd2bdeb60b52b7a82ac42b0e42f4ab7ace6dc112e46f584e390bd2f5eb7b89060056bd62f0e0ae7217a52bd6911253d4b97ac27541569) (ReplayFast.packedGroup 6 0x7da3860082e24f20259a3052088c44827965a3b29e98764aa866638acd1c75acacba0b6b38d1c786c2e361f710ec45068e18021d6b0bdd8db1add471d6b10e082dacd07956a385a883432cd4723c1106051a8e1712081b050d82dac19d6169b044d9628ac5471d8d04aa83244a2860cb0b651c2e24117616bb05b582bac2d360c9b2c51db9043d9168a3840082a0455a20860a851c2e2411760abb0b5d9e40416d60ceb05758fffc2d360a1b064d82cc44c1e1ec8a591c20042e5608ab0ea98234c2aa61e73389c5b48e184a09a5229c87622aa47089d0b1e828f417817923860092b3413aa08bb0b5d988b416d60aeb0eb58326c14820a710ec45d88e16a20b30ab11de4e47e4231ff37c15e88e6e7a155b05ad85d6c16d60ceb057585a6c14360c9b19605b08e113a1f5d0f2b87d9c3fde44238bfc9ae0af04715530fa982b4c3aa608d30b699bb0ac04715530fa982b4c3aa608d30b6985cac3b56082b04a19c30c3c855bc38b858813c19154bc385659dd24f50553c384569a572c78708010fe087942fb8763dd1e2f8554c3ea61d53046982b2c2e561dab225c8790ad387092506128763ae387089d0ab1877f417fa17fd0f719cb0add87172b0ed5820acac8156c38aad85d6c16d60aeb0eb585a6c1936765cb961c2bbca3b20beeb161c2714180942c38f8e85c742d9617530f4582d2c2c9a1e4d0bee82952f1875f4314185630e2e5617cb0bd595902e1871f1d349c8258ac187171b3dbe9ceb2fe876609274457d0e3e3a096305658272c3aa60cd30ee5826ac19560943349c8790ae68708ed0f9454d0e18020b8906588870410360a4105b5829c4851155438bf88e8b2ca870acb04e58754c19a61dcb04d5832acac815143850d8cf043e69414384be96e32fc8717a91b3585acc3d6609b30ed98754c2ea608d30b6985cac3f561e6b0be585eac66ee6c42be21c2754d1fa1f34b621cc15c3cee15a7222182784dfe94443847b8249454d616773b0882fe43b6e6f3536a25010ed6321d88bfc1da36458955f838f529ec92df070c01044e85ad4156a1d550aaa857543baa3030b5c1c58942cd24aacb9c1c340c3ae95383844e8558c3aba0813269e5760e9c066608b6c1c22742ac61d5d269e5560e3f821650b2c1c31443e51458384b182b2c13961d530669826ac19564c830b715060e18021d6b0ef5984a2dd0709633d4182c743eda16e329ec9e502f5070acb0f658272c3aa608d306698554c196616331ef796c0ad9071665053c5320e2df20a830f215520e2dc664838f7c9209289070a6d13af5e20e2ed608eb0fb5833ac2db60cdb21de5820e197a0abd33815fc0e113a15630eae8204c18260903206659c0e3c9216f1047685732b6070801384687f44c11a1e48a981c21b412060a74a181c59942fc97d03860082754125a4acd305e9dcf411760a6905b59e4e4a8060cb0a481c20043e3a09690ab48755c13f21ed8af01c240c2c856e0384118218a9c070afb3d9687bac2dd66bf4a301d300ce4065894ad01c258cf4a21603202e5c80e98061dcb0be58754c11a61f3304d99a7d2980709f9162598f72a807089123045900e2aca0894a201c20043c820b410b3a5a00e12560b7ca401cbe743ad57003a2dc8590aa007080506225800ea7b246f0a001c2fe4c4797ffd845698ad2bffb0801052185cac3e5608ab0ea985d4c11a615530b59833cc3ee61e730f24829943cf20c51054087ba4f29209b8aafec59a4184a57e904585e7f6147256ad0b1c5a7f63ad66b2d04755c7f615965f2d0ea98554c49fd7efd840085acc13664cfd0ea98234c3f621f330fa9893fc4f756afd8b85903f4111572fd85c4828a411da1ec920de82472b9fb1fad06145b3f6ad5a0a38a67ec5acc13661d53046987ccc3ea624ff04445a3f615764af114705c3f611a61ff2a87ec5cac115640fd8ea98234c2aa616b306599ddf649fe25feabbec290c2e565d7d04555edf616d61f7b33045adf63e3a0caf10d08dd8c3f39637d85369e3642dda1e48aebec754c11a615533abec93fc86d9557d8bd492344c7ba69d90b85565f64dc23fd13a44525f6111a0a8d0b4682b3c119e432d0fd3579f6a4fa767d0467539f6752a4bbcbb3ed2224f0f9567d864682a342d1a1ecf056787e9cd15a727da23e828e2a4fb0c01044e85a6c13360b6b06758556c11d60cfb3666858e288fb09193db05e1f6113a5bbd0eb5823ac2dd60b6b067587bac2ab60c070b8382bec14720b99046e858bc115a2f0caddec58bc115a4bbdb58c932b2e77b7dbd046754ef61a0e603d23a650ef612721d78bedec7bf42c5d5dbd84e2858bc1a1e1de12adec22b4f9e965bd8f8e877e42dee08831eb05a6f616e20a40a4dec2dac15b61f78a8dec227412ba4dd8a0dec7eb4152209a50b38830a29d7b0c0105c4822742b2a1d950b9787c3c3b1a1f35045d85aec16d60aeb0b4d8326ce7d16cbd8f8e8220c3f3a09e9241282ee42bb178bd8f8e8df7c12c568bd85cd87dac183570bd86418790aa17b1dd50f86582f610360a1b05b5833ac3ef60abb3eec5dcf6a45a4e2d055a59cf618023f0105c45ecf6148208dd05048754418b216a0a99ec30043ad61e7b0520828242c596d3d85389a9229a7b0c133ce65d4f6b0ba09850fb8594f61712563d384c5e4f610360a1b05b5833ac3ad61f7b055d904f647826610bf1ec2f643bb21de90af48b752ec7b1ffd0649558f64782449d067d879c4ec115a3d84879a8f613d21ee916ea5c8f62dd2423d05ec588f611a21f30a11ec29cc3ce61d5304698772c135608ab13d5590f6171215630eb282d94fb11683d860385c5418c5703d86518318aa07b0a590b62580f6113a15630fbd8341c11ba1ea305095df762e0e1f07067587bac11d6159b3b2e5af7618c60a631c589eae4478163dd840087c74cbba09690ab487b5c126e575d0aec59776b3ba0b1f0b1796ae2b3bb09252a6e90774115a1e6f18c096ae283bb5edd0f5796b72bdbb0c013b6e83104b5b976dda36e913743e9e5adca36ec22743eba5addb96e832b42b9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d30b8587eac3b56082b0bf285994c49716e32125c31b43c060a4306898220cc9a1744b85489962cd5fa0bf90fab9212cfd2617e4a425c7c7412c61ea526c582764a4a217190fa982b4c11a616d30ed5820ac2dc61f9d05418280caef9738b8539825cc3aa60cd30aa985acc1566777ca6c5c27a41972356b05215962e2ac60cb1040d8306c1436161b05b587dac19d60aeb056d8341c2ff61607049d9394c716208950fab832943b4a09a530c98284c1246703d0b6b5f22e1a1246b3375994acc134e590b0f72857946cd616b304d9856cc3aa608d30669829cc2ee60bf30fa9857cc2f960b73349990d4c10021f1d066b90b4c2dae600b068c87c6411321e39054087e7417d20bd93285c79042d71450b85c485a6c6961590b841b939cce3e65ab90446832343c6e7c0b2f699a6cc3b0a15850fd1822542c761e3b049d82dac19d60aeb0b4d8226c2c365e38be05c2e2417f21f573df982daca817169b37a987b242dae0a292ec9834643f4a1e493005c5acc3d6609b30ea985d4c11a60a730b05857cc100a5532bdf9c5c6ce34615890f0290b4c11e216d7068c87e94f3661d53053985c2c13b217e504f487a941a720cb91ab597ff2e3e75353066b965cc17f21f572ec982a94b57216e90b6b82234151a0a3705489f5ccaee60b6b040d85c6c166215890ec48264411e217b124798754c2d660bb30f2482994e68548f3853982fcc2e1609d9044285f942e321dc30ae185994f1b1577384b18558c17b60d0706628348c19460a130b099a784c2a616e2beb9c200413561dab2a668754c11a60871053987d4ce2715973ad5c82a34146e5263040d8586c16d60aeb0683824ec63614e7385c4832943c2a09152539877242f9250d924a9529ceb5720c8d0f1b9a6cc3c0a42d30ad285b5caf660b6b040d85c6c180e37190ac4876243eae08f10f42834643f4a0c630bf28348c2e163c910f2255ece171215630b4d87e6c15b60d070f649394c14261f510fab857b41a321fa504d485f9411e265b38b85916ce3aa679b384f98282ca00569b3866b9c68c16d60adb37a99394c2dae5d930fab5bace3d42515304d385ea42d1a63dca359c5e943fca0c1529598269ca2a662b2a959c5ea4c6a562b38ae89c4cc2bca366b0b5987acc136615b30ed98754c2ea608d3066985b4c14e6177305f985cac2c161f530af985f2c16e617ab3499924cc3c0a6753040285b5caa660d190fab85d94afd208371b8c878dcea670c8d2b20554ce10021dd92d9483114104268a2b499d4d4c92674353066b5c4cea4665353066b82a942fca5e338b8587c2c111676338ea985d4c11a615530ab9827cc3ee617f30f3990d4aa4670b892d5c82234191a1e3734199c68c16d6169b0f6487d441952550104585a0cecea60b89041b96ae4111a0c8d0f1b97b4c2b0a1d85041185e8ce3a60b6b040d85c6c116237190ac4822a479821e9b04cd87dac19d60b1b051d825ec14f60909067285e3413aa1eed04165c74e171215630b4d8341cc4721ec8af69c2e242bb651390eed5db4e3bca1dc50ae28335c2dae635304d39454ca6a642d33169c7f94cea542d385c48558cdea60b6b0b8d8576c2b121ff10f6487a6c2b361f6b0f7585f6c3e0e0cc50bd18328cfe5a1d84b7a9c2e242d360bdb323187b22cea70b890eb2990f43d9208230b4d9a2e43b0953538b389b48ac6a7168d3ee150d4e100216e904ec978a417b20a8104a087904fec616b90602834643c714953851b82a34b571515384f0820dac2a70a830b3285f943b266a510b855394e11a248ccbb29c588c3f860ba4b329c2a94c3261f5704689233415b60b6b040d9f58c3e627c538f50878442dd20aa505ec829cc74961672a229c2e242cd2092504f09b7c491720cd7045d82aec2d761dc505b5833ac15d6169b050d8326cf52615890ec482fe43ce21f570f6487fc42dae5d938fd28346473554d938bfc9e88aeb2770c304a15564e93260a12b2c9cb12c178a460304158fb5449fd49938b298328c2cc55193a001877dac3270d190fd28ec62fd2716650532879241366456d046987d4c49fd4693b15193e8af5275263291656a4ebac65092b549c22742ac61d5d05ae85d742bfa1dfd05fe85ff43c4e0927042b87cdc179e0c5d0f2e87b8c3bc63f9736c15424e3d920a910b3682cc418520b510bb882902ee271d532b89c7d2c48024713847696b8af62747f12b0982be4162a47e53d129ab8c84020acb0b6587b2c3aa617530469826ac1696092b04b1821bc16fa7ffd0b879fb8c154a1dc5063685f942dc61e6512005584ea82615a90ed485ea417ca240106338754c18967c13298197392f8274aad267187cbc165e741384819b8a2a827086f04b1822b4f9ea170f3b71831dc13f21dc536f187c549112169b05b58301c3cc616630f618348c84020acb0b658754c2ea61f4b04d582d2cdc4a5e4505265b78e12c66ae3210082b2c2d961d530ba9826ac16967ee30636890042dc61e6528845fb8e2c9a0a4d0bd887b0cebe176e38aac82df4125646e3846987b2c84015ae38b7885b32d5c7170b05458754c2da615cb111f50b8ed9fa373cbe71c270448955ce38f01831b4a1614ce38ec68e13ae9c7096331dc8250c3c866b630f018320c2dc609ab0ea982b2c891140e391e09d842fec716e9058257d8e2e3a0b1d063690222eec70b8904c68a3848d46094905489998ad6c709430f0194542e6c7512d060054d8e3c061ea50adc50d8e3f4a7108beb1c26344e315d63860082e2412921f5104f693d348f9a0b30bcb1c5b9415b21f5904bc9e2f43b715163aac182002c2c70c010fbd82bec16d61eeb045d85bac76761f34b331c32c414360ceb044d876242b120a0929a15498e152259e0b131c250c140609430f218780c19061f033c6c5518e17f23718b231c7fc41189446384ea9b28c3e695863844e9127471620ab51060948e42cc540638fbd82dac13761efb39c153e8e1802793918ff82ad2cf475623060051e8e18121ff1339e56e8e2e360c9b25d1c2dac15d61d6b0fbd85aec8279) (ReplayFast.packedGroup 6 0xc550fce5efee12c6156305ed93d3416da15ed05098584c3c921eb30ed985d4c2da61fd30579879ac2f5616510b7182a0c12f21d93048c8348c2d897efbb4fe9ecb4d15a28e1040d8306c1436161b05b587dac19d60aeb068d85a6c3f36165b046d82b6c13b60d07048d82e6c14b61ddb0add8226c127609391c589c4ec3e5a0b2d29bd9edec111e1dc504e2859dc189e660931665edeef0f60c4f0ae2859dccc1242e2a9bdc2e242ac66f3b0b3b96eec3c0a787b062785814e4f61ec9051487d44f4f60ca50ff285694142615ed04d49ca6411e2699b0efb87e941a3265b30bf25e9ee112a17a50bb297aac3bed727b860082e24113a09490b38826942d120b850ac282424167a16810b0c5e1ee1712156337dd87b242ce20a9104d289e8c112a1e6d2a565beee2ac61f510ff887594135208950af69fcb2b7770b89044782814154a523b0b749f5cc189e5e330bf285e94112a71bb20dd87b24a9761ff1064887dc42d1171bb856585b2cec661ecaa0ddc3004171209630ab187f943b921da50b448284c18120a930651829042dc6164106368780c9646091d052182db416066c38aa5dc3004171215630f6487fc43aca76b90b44822543ee21f1304498570419e96f3bb3048dcf414724b45316682464ad5a1df706278223c3f4a71090b8582a2c3aa616d30b598282c135615cb329dc792412c615f1047687914994a091cb89dc3004a7aa4cad0ac487624111e0c4f04e29e8ec2cee660915f08dcf2f4771559265694f54189e4adb0447548ee108a7d9b27ed9d0ec88761fef064696ae2e877166f06469b044c4c5443bb9ad822b4b572088d064687dbcf27a0cb12931822b4cb460c913ed153f6e15ea4adb0f77829bc2b1a5d933a2d82fdc2f4a08d139ad83004113a08b1040d8286c16d60ceb0b2d8236c15b61f7b04038341c15761607049c875e43ef223c11c589a66c18b20aa10ac19f40c11ba1da3045a834f410c54adb84c692d6c16de4d9b049c85ba4bb26745b0b0785e9411a25d9b040d82dac15b61d79048c8276470560a730b398754c2ea6157304d587dccf2b5575b8ea98234c2ee6170b0eb9876acf2b54b5bb0ad9cd6e3d42535bbf1e829cc2ce61e730ea985d4c11a6157304d587dcc1116795b84b185ba4bb2671090f1c83194a905615bbd968a38410360c1b050d8586c16d61f6b067582bac2cb608db056d8341c1236089b049d8e2c41272645b044a85e94e8b70aa52f199c422c8b71fe52071830042ac65d930efb9bd84d3361f79246685a042b0608a10509856242d121da50f9687dc2f7371f1d044e82464113208f90fce8260c87370cdd046e5f66e151a78c2aecdcf204f8a64002a6cdc236c19b60b6b06758206c11d66d891e405a66e919a1f7904c187962a3371e49040d828a474497e9b8f878563c827a0c8ea74dc219415e21f28ab4dc776417b216e92d1e5ea6e1802089d062085da43ed208e9067482b9c2bae17d7059b822dc2d6e1eb70ac082e042cba5b1b0456820da9137080104b18776417b21f090f998754c2aa60bb304d585b8c3cca1f290f7491ea2b637474b35a59446c3d8a1de50ee28571419ae16d731a98269ca2a6535331699bd4c16d6171b060385624b06a64aaa88dd046ca56609a6a08dc2e242ba2742b0492961acf8d61e372bb59454cffd609492d5c820dc151a0a3705489498ca1b2081b050d8772416d60ceb2cb98346c11360abb0b03858542b124acd0b3185d1412117febbd759254c1712098d2f69820dcb29644530fab9c7ac2f4a43eb28759c68cfe9608b0a1f5c7814c5a61d850b6b8208c1a3271d305b585c6cdd5615890539823c48b6571ebb4d99faac9f56158505b58e2c41036171b0f83856243dd6159b1e605ebae194a09150ff2820dcb572158d0546948b4146e48b934d9878142b4a48eb05b585c6c180e1d890f428798a91d76f532bd985b5aa1d70c1b050d87dac19d6091b044d87624109a1f70abb5c7b942bca366b0b59826cc2b661d5304698334c14e6177305f985cac3ea615f305b9969acf2d5656b85469d64caec1796b953590d4c111a0cd7041b82784bda6594b0fab984ac2dae62d33455824543b0a7de105d183312b4d728c121a9828dc19ae08370548859c4a1b17c6b864696ae46cd616b304d9876cc3aa608d30b699630ab0d71715060a8785417f21f5727d5878dc191a16832bb096ae29f577bab051b82a3474d61da93c615eeae131a412b34559454c106e44533f5582dac2e3615db06039c68cdd5615890ec28781414e608f104118754cc95616d70fd283464f3657eabaa0582e22bd57612b0f245baae2e3615db06039c68c2b121d850f02823c4104664ab0b6b87e941a3279b304ec8754c2e16172b3a55c5f943d4a4d8ab255c2e242ac649930ff89f622d1571ee50af28d9ac2d661eb304d9856cc54d61d530ba98234c19a60a1d053985dcc17e608cb0fa9857cc16e6083721a982784c25616d737a982dac2e3608bb060385624156a16630478823541a4615ccb095c3464c015412bb615857946cd616b304d9856cc3aa608d30669829cc2ee60bf30fa9857cc16e6083721a982784a6a60cd6b615d454ce3e60836ba15c2ea4b572088d064682a34106e1e37051b980ac17f246cab015c558cde9650fd39c59e72c15226afd3d6587d5c8006081b050d82dac19d60adb06838581c9ca638b10f3185e943eca17e5050982a9410460cd6bce5deb2cc69651cb0fab82dac8a1551cb8fed858ec180e6acb044a8e2c4160e1f6b0b6d9394c8d971f573d65d43f4e716794ab565c558c194a09150f3185c4ceca650fd39c59552ce2961ea10fab8776417b24e530f74827a42db62dd50fb585b5c160e5592bfa5c2dac3ea24288b7a5c2054144a0825066b9994c2dad474b842682494a6966b4b8ad498d4c2cd209a6a9a5ddb4cf915634ba2a585594b29616d70f5087764d47a0bd8aaa5dd12cb296454b8fab9e52e9096714aaca5c2fe48a163f311b8c5c52e10027e4b127f98db4a4a17e4b8f8e8258c2aa61f5305698754c11a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5d0ef19c70acd6f09ab0bd58754c2da60acb0ed991222e56f1efd065a54ade2fce0aa53fb150ade3b8a723cbe5bd1cb410015cb784a1996f43c854cb7840085f843fc20bd0b25bc30cc2c661d530669826ac13965d24b85bde514ac2150b78f8e82fe42dee2c8d0fce8280c13d23990bb9bd458c3bb157378600876244ffe171b064d8255416d60aeb0eb585aec14821dd5055a574debcfa1fb6b69bc240cdfe14d378b8e98df4163955378b4696ae2ca6f49371b35514de8fca7937912b90802b26f0c6d349bd83942dc549378b59826cc3b661d53046985b4c2e5617cb0bd5995aaec6f0b89059889e8ce45946378400830043ad60a410b2082a043c9208ed32c1508de2ea61e6abe1bc30041712432d137087dbc3ef60cfb057d82dac19d61eeb040d8266c2dd608b1065882d443ea227b0b7ebc30045a62089cbbebc5a6cb7ae1689047883024a7ad5bd78f8d87dac173672fd0f2454f5e10020c010eb5829042c820a810f249a784cb0555d784f48280c13b20a4305dc87ae2d3af08830f018290ae3af7ad705f08761c3e8e0a270ae3822b4b572168d04c3859a4893a4042bd6bd4f0cbeae72d6b56bc754c13565d24b96bc233c3cde089704e39fd5c2ba25ab9044683234151a166f05379fbec2e2a0c150f0a85fe42cee49e7206bdb55c2fc97f57aeab91d5abeaf16692eab8233c3cde089704e391d5e2cce5bc3260089dace17217e504558f17c11a6090b0be25755e2d1a1666b6abc258c2e161f0b06458754c2ea60cd30ee5826ac2cd6086b06559f95c82af5a970b715f95e84961f1caf2bc2b9414ca4a1706368780c40c64256a32bc7c74110608790fdc87e7413d21eb9179c8276284af0a73056585cac3f56091d05218344c16da08790f618276415d21f850aed82dac1a0e0a8730935fe5e2ce2097123d19685cf32e0ae505329285c18da1e031fd18754c2ee60acb0b958247414860b6d0fdc97f642b720b6b0f088206c166179978f8e8258c8e2e1d530b598772c1356166b214b85f943e160c8b0ba98334c10d60cab312596a5e3e3a1f6d05419ca5e3b260a4305918f582852f0b890f8e8227412c61ea534f0879242dc60a2905418764cf6321ec9069182c8c3d36099b0fce87dac19d60cdd0bed833eca07a08dca38bc2e24113a170b056585cac8bce17e5048c85c643d4a69e13e0b824743c921fad05149ec643d92169b0f4d8266c2b360b6b0fb5833ac3dd6088705f5833ec3e0e6aa70b509e364106a439aad0bc2d443ea27b18a50bc258c2cca0a65117f5885e2f5616d32f205f05e3e3a09630b59826cc3b661d53046985b4c2e5645e70be585eac2e3250178b7187e7415060a03052157f9e12c61fa5068c984ac8bce1d530679827cc141609ab3cd982014aa661e7304698222c2fca1ea50f2485b8c2c520a8304bc5179e14e6170b0b959d2ac13b149e78b72827943b8a15c504478313c8c4e169b0f4d8266c2b360b6b0fb5833ac3dd6081b0b8d85bec180e08870bed823ac19f61f0706009749c3c220a91064891e8c148216890be085ec4a0f27ca70ea9829cc2ee60acb0b9585aaca40e0801060087c74113a09630ab1823b4123a1fad06369aa9c2dc615ab0ed585d4c11a60af30fa985f2c15021ee90edc87ff43f060a030fce82f0c3e7a1719046e825e42bb20a230b1482d041926095f0acf8284c2ffe1edf0651857fc2d8a0ac5043182bfc15420a85051e85dfc3b3e1f9f05ef830fc3c7e0b3f0f9f832fc2d7e15bf05df87efc18fe167f0ebf87dfcd34e0a5f04299ce9e3cbe09ff0b7f823fc17fe0b7f0fff825fc2abe0a7f0ede821fc10be17bf38935a69e3e3a157f0f3f829fc16fe087f047f85efc3dfe1dbf05ff826fc3ffe0abf0aaf876f410bd6aa78ab182a4c15060a1305218208cec797ca7840087c7412c6156305c18554c2d661dcb04d5859ac15021e490f74823b4e64e16e3054982a0c3b260a13069182c8c104616c50fce8218c14b20cdd04fe5cc9e18da1e03048e876e4666216caae93c30041662099105a887d44f6320a410b448590411e2562729635c49e3b7e09bf055f5849e2ac616130f018284c14860ca305818294aac4f080104769171a8c4f77870b3882a449f8e0b6b25929c09c3f5a1e490b598754c1596172b0fd582474d3c21e0305218344c110609c3231c5c09e1036171b0ecd82cc42d12099104789551a9f8f1d6b0b2d82f6c3ef60d07040083004f28e08f10604829042c8252c704769eb1c17361f6b060d82cc4132245c78f9482ecc2f6608730ea985d4c19a61dd3053985dcc16a60bcb0ad587bcc3e220a81058c9f51af58f0801397e9551c15960c511fb754b1e10021f1d044e879242d661eb304d9876cc3aa61753046985b4c3ba60a730bb987f4c15e61f530be585eac3e220a81058c9f51c1322516305988576418360ae904f487dac3f3a09eb0f9e8ca02fa8f09633cb1825e415066cbd0b715551ee5fa08ed339482b2af28f0c01044e8558c170616890f8d8226c15361f6b067587bac173615bb04fd8286c120e0c29059887eb43cda0b51050982904194616410b628596410ba0c7d0fde8340cd87253bd05b6878343d86091d0bba85b2c172a1753069982d2c18e21d4cbbc3c2e243d920a290fa887fc418025987068385c1c16d60ceb040d85c6c11d60b310b4487844192217b1052085f04a40d598784b18558cc90e1d6b0bb582dac3ed60887042d826a416da15ed05098584c10461e490b59876cc3aa616d3056585cac2f56091d0b7187eb415060c930ffe8290ac90f0c01044e8558c9c0e16890b8d87c6c11360a9b05b587dac19d61eeb27a68296c3bb60c87050d8241c16da15ed05988284c19220823052082e143f0a17c118508586410c6093d069183514192641830fd682354123a0acb0ea982ccc3e960bf10ae65381e180217b104b8829042f827bfb05b58206c16621e112903c792410021f1d0b5987acc13661db30ea985d4c11a616d30f69829cc2ee61fd3057987d4c2f9617ab0b2882a04f2c61ee90aec833042e32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a90b468225cb572097d294f53a7e3aa6175306698772c1356166b0435832aca49e275f36a254a7ef95e7f34b14fd2224c76a099b121899822d93f432f21009e514de6a0acb0b658754c2ea617d30b5982ecc3e960d2b04d5859ac10d61e4923479093c3d4a5ce2b38fc599c8e3f17f93e8f82a341206089723f29bedcfb3670af32575f47eda3e0c8d2f425b47e8a3e176f0efb829bc8f6e166ea28fd247c2ede0a6f2ec1859ba923f611f0537826342cdd611fa20f8258c2ede0a6f0b378225c2cd24e0333779a7f451c279fd31668223c189e09c5379d8d9ac2d661db30ea985b4c3f5617ab292785b8a883f16650541829bc2cde0897270199bbcd3fa79fd31668223c189e1f6d0552827142e46446f0ec99aabc6cd56befa35782234191a0a8d0b46957ba87df7e570b715f7be10020a8322f09b20c3c421650aaf7dfbbc3dfa26e12cbe833ec19d6099b30f78239aa3df16652d4b587be2ff233bb3e1b5fbbeb9de17f90af09f3bca5de6b95040f59bbe2ab60b5b05b5833ac3ad6169b050d9313aa5df0c0125d78227285df306b0bf25f3bed72a09eeae77c799c12ce1de132379c9bc11ce0c01045698ed4ae6e7b6f0aea87754f0de16b5045d87aec16d61eeb0eb58596c3eb67ce305205edbe1802089d055a822ec197616bb0f5d82dac3ed60aeb0f7587dec1a0e0a5b064d8781c3eb638b10ac48798c2cc65e6f042e82cf49baa626eaf37c3004113a08dd0b3e9d2b41871666f844e857543baa08dd3c378fe743ef5726fbfba8239aa4df0a0d05ba589bef0de08b5045d87aec16d61eeb0b2d87d6c4895646fa0379a1ba88df1f6d30a95e1be18027faf044e5a1bea0de0b15293e92222a0df08e704569b53a80df53c304735febe12aa1e5518185bebe17da49b6a7d7c258c3e660cb30ea98234c1356088b35d7d0c0c2dc54bafa7019a7f4d15a6daf051c825543caa2a88b6d7c3004113a4e0334fe9a2b42c7271af045a857543baa4460b8d7c2aeca45a0ceb05348286ca4c55eaf8ae19493c110a70fd063555abe3fba0a54b357cfa44188946afb6079823cc55e53ceb557d08dc3d654aafa7489e642e55f166521db54abec94208f2b157de30ce85e7cafb85798ee4e95d6caf8f8e82b74c65d74afb25785e0cbc0564af8f8e96d342c8678893e9c87b74b0ed70af8f8e8258c3ac60a6d0b019fb842e3a5b4d3c4482b2c2d961d530ba982e2c3b960a4b0ada87e74c65f1edd053a50cbe3e3a63b904368a0c44bde0acb0b658754c2ea616b30fa58772c13560b4b04359b8bc3f62768f304199e42dc5f080104b182a04845e16e30fb687c743de26a790fce82b743dba6d092c3b508be3e3a16032da687e743d4a77b6ba17c20042d621eb10ad894bc412c65a4504ab9f3d4c76a086d0bf385c749e9e0acb3f71879343aa617950ae187d2c135667910b7187db4d4f153cf840096d3c2d621eb10ad88780416021789054b94bc4b48a4db706849453c154e095704b19f3d4c76a17e72161831b4c96e42cf05659833c3aa61e9704d59b53c2dc608170fb685c8c953142cf9f7f974943d2e09ab0ad59b53c3aa61753040b8274c2e161fd3063085f4486c60950b067c258c1596414f0ea9833b4adc14f4f8ea582d2c3aa6175304d585b2cba495b4fb12796ae2d69f0acb0ae58754c2da616b305459c424ba9f08650f245b53ead866b193bee8562471620c0934a783054faed694fa93e828e417324e7ca8a7c5fe42cd24ce2a0a7c7c7415966d090ea985e0c15ba0b8b04da94e828c9f1f05316182212b49f09c50f225a93e10020b410fa087f42a49f0c6d31db5893eff1e744ea127c258c2dc60c830f3294332989f33bb39b15d13e8402794505659bedc9e4a1d532e7a85acc1356166b3027dbcd4b7ca74e4bfc7c20043e3a63b912f79523c84027945056585b2c3aa617530be985acc17661f4b0695826ac2cd60b4b04358792411da16f123479a9e4cf220add3684831b4a3c2768f04f282b943f625f2d182987ca2ed1f1f1d0f6e85b743a99468f8f8e823b42de26a7933c882b74e0066d4504b187a0c132616930f94946e43ca1548fa5e190802c91f0acb04e58754c19a616b30b19879243f226210b047c56a43b5217a90f72857943bc27a0f2a879ef943c91470f84b1931242f06160326b085b8c19da6a64b187c21b43c3a69e10bb68580cb69a5ce0ba87c770c1109550f855385fe4d21e0a9737229338ad21f0c0104ab96914c1864ca911d8856243d2e6029051c8300c114267910f9e8d9c2f41f3a6b055385fe4b81e0a9704ab932a43d2e090330145703eec220956b607c25f43dfa09572d5c85ea4ca6e08e73196827bad01f0963069282c942e4a1f25045287d1c3dae15d70ea782f3c3f9e082f0fc499bdc3f4e17f92efb925f4119e15e10b12859a4acf95df78b129cef42c5e69f70ad49ac34119e08ad12689c9f2d3ef08cf0af0974dc171e5dbd0bf282a2c2da615cb058e85db499521eceb37bc5ea42d1a1625257b87784119d4af784679f6f42c5e78f70efc85bdc89ee3eff042885a0c15963f110f3c513dee1ee1ecebc7bc22b4c76a7a773e7a8343ae1ef08ad3e7a98ed41a1e7a770b8a830543bf216f728bb9c424171e6b190ac483024faee0acf043682c4412062f52bebbc7a348aee15d5055182e64aaef0ab517ce972228aef0c011d4a939f41482169b04aa8fe72a2ef170b0f858322c3aa6175306698772c3ee60cab2e5b9fa947b617a77ae9b9830c171e158904e2823c42fca170b0ea98282c188a1645048c96542a8ef0ac7058b8792288ef1f47051396ae2b0ef4201043682b2c2d961d530ba982e2c149615b5053a5bede2e5653b731dc5dede18da6fb8abdbc5ea4cf6f64b7265b51ede9c0668ad34fe9fd0ad76f17f905fc876dae76f366b210054edeee92366ab1dbc570cbf0543b78fb68764afb6f56c32aa8576de10020d413285536de509e6ad730db556de17d61f1b042d85a842d1209a93d8c526de17061fbb0efd98332c36f172b0f219b49489715eb7844e8558c3aba) (ReplayFast.packedGroup 6 0x1f7305b594cfc2e361e115a2082cc3e9831f1d04b182b2c13967f3f0ea98334c3c1e1dcb04d5859ac19567a7f0b7182c0c3eda7296f860c31b43c06df4104e59fcfc19a61e0f06559e9fc16060a42efa0c247411dae740f7a0c27549b7daf418b59826cc3aa608d30be585cac3f567e56f3a0c7924d3c216b304d98780c3aa608d30b9587eac2f960a433f2b82c0c8cfdb341becd827bba6835b7f61a0827bc151a547ee1a0f750411ce168d31ec82c73ba8315d17aa08207c191a58952b0896ae3ea830963057a82635108256110bb78772c179617cb04158754c2ea608d30b6985c2c159617b30f35826cc3b560ad3048e859a418daf0410f2485b8c2fca0a29054982a943b1e089d0ff69625410861d932abf9a70c2e46154f365fae104a8c61e0f522082dac2e361d9b397e87a6c3ed61fbb0bbd82fb568820b31064882a447e5a47a30eea9b6fcab6e0c7d24db6d10613225a170f94823c42d11a44185c485a6c3d9216713beb6e10610360c1b05b587dac2d360b9b397e621076082176ef820d64dc12c5b04184b1834242cd2557f684082a451d020ae50f5282a943b1e69c30b38af604e9fe16e3048e856ac3b5617ab0fd685d4c11a616d313d185ecc3ea61db30ecd82e6c16d61f6b060d87c6ca8c60b310b448783c16a208f1231b6f6063e3a0a9360c09518c16621e0f04c882a0cf82e5e3f0f24ba6043aa6172b05218280c3e721f9d1198879e3d303080105d9833cc3e5209790478834842d123be50b20968fb83031563040d8306c16d61f6b068382e6c14261e6d13d163a07250217e50b858322c15165e333fbf8754c19a616d30ec78772c2cd60cab0ae5859c4b52e091d0f0787eb51101928184b1bfc04e9fe091d0fd6831b42dc609ab0ed582eac2f561d5304698334c2da60a730bb982fcc3ea615f305b9876cc86a61e490ec7829942ce21e0f4440c9e8c17f268bd3eb17420612c64fff05498758da602e7017f80c31942cca154f0f0787f155e030bf904689f58ce35e7b2d26cd9bafcaeb1e70185c485f942e160c8b0ea98334c2d661dcb0b35832acb52e1e0f05fc9466cfac5d30185c482b94154a1d8f34e1a9804e35e7b2d34fe8f2049b36081b060d8286c2c36093905b587dac19d60aeb0b4d87e6c15b609db05ed8201c1a0e09eb044d824ec3d9271bf051487d443c9216b30f59826ccf82e1d530ba98234c3c1e0a730b05857ccc67e594b04028553dcc0309192a996980617121f1d0ff68305417f21e0f3daf82a0cf82e154f0f24828a43d921e9b04cd87dac19d617db0bbd823ac17dae8010ea98772c2cd61d932d4b8348c164608ab0fce8234c13d21e7304ec92c8c1232164123d185b13d0030c0104e9829cc2e5645e726c58246416320bd9043085904148247a30eea82d44ab6d4fff840082e243e3a09633a7f9fdfc123a0c6d0b71826ac2b561dab0bd58754c2ea608d30b69829cc1856172b0ec58232c3d561f530be5876cc3c920a290f6485a6c16d6081b2a318783c14ca7b5f0bf29179c9b160b190b8c82f6415021f9d3e5b87c8c14060acd06269097ae9ff096305658272c2b961d53066985b4c3b9609ab065582a2cfcfe16e2bfbfc258c2e160a8b0ea985b4c135615cb0b71831b412395b7f8476931fc111a0c8d054685a34103e09ef0bb78239c84fe166922bf555fe13aa41bf203f515fe3c9269e10b59826cc3aa608d30b8585cac2f967e7f8f528780c2fca0a430bd282c0c8cae467f8f079e9fe17f208d13eb19366c1036093924de589feb39a1f9ca13fcc3acac217c7fa851971fe156a20c13337531feb572570d2b08551fef186647fab08855f43afa1dcb0be58754c11a60acb04d9934da80ff08e70684859a41a5a4dbf2def8553c12aa4c3f38ef8345417f20a090f079e48c12fa7b5ea1dfc5e448bc17dbf85688316483056dbf85a8942f29b7f1669069685824b7be095538ef5e6fe110617190b3c5a6fe13d20a0304dc5c6fe184a53d4a8dfd5abc3e3961bf85d485c22837f16552f5f5fafe3ea6757caf5fc78b4b6bd6ebf840d8306c2c360b6b0fb582bac2d361f9b056d8276c17b608070683827ac12760939319f5b2fe182a16151e408206c1836161b05b587dac15d6169b0fcd8341c1736093b3c3d5fcfe12c60acb0b658272c3aa6175306698772c1356166b0435832aca3de43eea99fc27a4462d633f8600822742ac6156513c0875e43ef2168106488255410b21583131c8237414265523331f822d4181a2abaaf1fc5c64110620dd22f35d8fe3ea20b511f96598fe2ac61f13058982252b47f0c010b8d8226c16d60ceb0eb58286cec460a40ae1fc2d441812334ca61fc3004113a15631e409a7f4eec6081b052087f1416d61fd505a88282418f61e7b04039060c2f1a533d0616859f42f2615a2adefc3004c8727c43045d85aec1a2a0b6b05759fe6488c61d6b064d94b7cda7a1d88a2efd5d643ea20b511f9694d0ca1b171df860082274c9be0a410eea82d44d9be0b6b0ef587deca5be0d1523499c6bcbb3e1f35051e82372a5bf1589064d82bac2d7668df055a5b37e1036171b1e40834542b1164df8eb59a7f416d60d15143c5a37e1802089d0f9a828f412aa08dd052087ef416a2334ca7afc3004113a1d6b0ef587decf6797b5faec997f9ab6bf0c0105c4990e411760cbb055d9c6bc16d61f6b067582c54182a1e150eb585a6c17360a1b2d495a57e2ab215570f7c85dbc193e4c5ea0afc22742ac615fd2f5b5b97ebf6a46aea72fc20043e3a0c95054a87a54132a09af05d7834042e02625ea92fc2a0cd905625f84be9ec4a84bf0c5523285f17e2ff252eeae2fc200416820a54a62fc26dc10de162f058f8229c18de089f054f85894d7dd705f84b185acc1356166b13af9c392bf3f17a90af28d9acef3f16b30ea98774c2ee660a4bdcfc258c2dc6356b0b328764c2dda38a0b1cfc2d3cd01d439f84818e642fb3f5a033c445767e113a1fbd0bde85a82eb3f519f0f508225cd33e499f0b469a182d33f17a934305267ef0aa540d2f425467ece3e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81106248349c3b8e1e870b2382f4412060c3305198754c2ea60cf304d587dcc8bc22c870adc62e463e3a09633407b76443b3a0b430ba187d0c18ae0c9d0f4e979b3bb2308010f8e83425ab2209690eb48339d6e220c36eac8c20043e3a46af0b4a826541a2e0d010b809689418cd999184b182ab4135a08ef0ab382a342f52090305889d1844341a191ce88822343df208ad39d6a1c44c53e15890ec4823c42f6292910bd4aea4412c616ad0f56823bd8fc274130af76ea471522680f5548baa4619ce47e4d548d823c1a2e47e4c548c771c3d0e158d3a0985f1b252308014a4887c04110217e10ff08304418920a490ee3bab8410da158d0b8e92985a42217c6ca48c258d212216ad0f56824dc195e08ef10d0b1f84159615ef0ea99b8a45f461f4b0601b7d832123680f7f8882cbc152e0c372da77fc4610021f1d4b8891abc12d21d690673a04442b1ab711a7929b4dc3d4d9711840087c74152a09956d7061c463e3a096305a187d0c11c60ce306938315c2dde629f0ec485ec410da1e4d0ea582d2c3aa617530b5985b2cf9c19d11c68885924168e1ef931cf63447c022f8115a08b8845e422344f0f7ca044594229a11040087c74dc521603588891abc2d2a1e9526846c44610021fe1060887a1c996e563924c4604463e3a09630b4e856742c6e0c373ee69b8a415961ecb04e58580c3aa608d30669826ac12560cab0b7182df4e1799a1185978771c152e5b4ee508c7cbc2f8e46aef908c3234151a1f6ee908c5db419aa4238f108c7c7412c61d9d05a185d0c3e860d27062b832743d3a17ef064687be4bcd9b4118ad485ea417cac9e142088d13c2ecd84119a27ba783f0230963055685ab4135a09370b0f857bc11de0c8d6ff085ea4689e1566f008c258d47c216ad0f56823bc151ac7e0eff0c34742d9609cb0ba98334c14960cab0f7c8240c51825b4d36579adf38fc30c01045698a7c995273ad0ab3856243b1217a9047892a641a4630092ac88af842c71a3e18f8e8258d8bc217430fa18349c18ae16ef0546822b4c53e4ca90bb3821b42f52171d364c9d3a38bc3f1e10ad485ea417cac9e12654ba78618ce1ea735f772786d48a384f0f437c786115a73ad0f7ca87848846eae0d0f0c20043e3a63b50ec4932a42f62e6e135f7825a43ad20ce7061b87a9c151a4f25369b79b8610021f1d054a82654165e0a8d6d70d3d3c10da164cf570c20042fc21fe10ee387a1c151a64b705e864b86171215630656856b4175a17ad06138765c1a6e15cf05578247c2e9209e30456bfd83a9c345b92d5ca0384d93da4e1844e9e1bc11ba0b51047d87dac936d98e1844e82e0c80c608dce470c258c15967f3f0ea982b943d4a1dcb04d5859ac82ad80e18afc9523bfec3f5610f7ca7d83bec36a7933c867d86109acf60f7b0d2abc9d224b90e7b0e0d843ace168d4bb06dd86de6abb6138ea65d8776c2fb613ca296ae4df6e46f8fdb0d923c8401bb61843685c74f1860acb0b659c2bc3aa6175305c58292c955e15b536579c17ccf2183618bfc859a55cc2088d0ac6876343bde0cef04819e223eac315a90ed485ea43dca15e505f28d9ac3ace16b30f59826cc3b6617f90ea985d4c11a616d30b95879ac2f9617ab4d30ab984111a158d0ec6877bc19de470f2b206b9861802089d15108fc8414821d6b05b58556c117671a31720828e4156a1e7d37eb66986d39a0a8d329b91c3c3bde158d33d16c9862e3e9260e930c78f41a059261b4af82c7d08c1a2618bd485a34c7b20d1cfe30c772c2f961fcb04158754c11a60cd30b69829cc2ee60bf30eb9877cc15a64352e230eda8413b184618b17b6183f0c3168d2abe6e186abae1f9cec30c26dc10de0c9f04ab8229c18de089f054f8555c11ee09f97e50856a4175217a90f72857943bca366b047385acc3d6609b30ad9876cc3aa6175304698334c2da60a730bb982fcc2e561e6b0fa9857cc2f960b730bd595844ca6e09ef0bb7876357b427533040f6f6873b42435334e16768610020c010f8e822742ac61fed45508553c86a6612b30058783c11321f1905fc823446e321f9d05409ecb4d3fa081b066e8590416d608dd052082b6c2f760b7b0aea8260cfb7e17f136df9ee6c9ebe0c5305f66da8610021f1d05ac83084113208610fce82504ea1dbaa1aa9982764b6520d050482946fc3a998aa1f7a087c7412c6af010f0796a5cabae16e334eb87e73f943d3410f6285b9413ca1dc539ec8763d4e4256110bb785b6411b21dcb05e585f2c3aa61753046985dcc15960af304d9876ada14209ef0546991fba143a0a1040f83234e16da0a18f46974942d1a0c4304218239c2cd2ef415780876e43c1e1e115b90c25e413220b317390ee1043c91a721d9a0876d4aa6e08e70b3496ae4111a0c8d040f85dbcd97eef4104008258de182f4c157808783dbe821fad040ea5f042dc609ab0ad5876ac2f561d530ba98234c2da60a730bb985a2c2e5616ab0bd982bcc3ea61db30f24828a570823c810f0aaf8841322763f5a2087ca4b47e09f13e446f88610020b890f8e8227416621e11064882a447e5a533f0f6491e8c2f821dd51ab582f0cf1b2169b0f4d8266c15020a430f9e85c6416d61f6b067587ba43ffa0979062d8576c117609bb05f5833ec2bb216290b5082374b8be159f0f2a87b7c3aea1f9f045a8c284187a1d9f0ec28257c17be0d450bff830fc2bfe1e3f057f82cfc2efe1f3f065f85afc2b7e0bbf0fdf831fc2cfe69a70ebf8297c3efe160d39d365f0615260a836d608754c2e560a430501acf043d6609b30ba98234c3cd617cb2d4b6cf063fda1e490514ae105a3820bcb041585d4c2da617b30f3582b4c3b260d23522082dac2e361d9b5a209cbf416621e9b064882a447e5a1f6b23d1877542fb6177b0b6282fb414b249b6e8e0c2e243e3a1fed2d4b87e7412d6156b0f9e85c64164608d30669858ac3de60bbd04bc8235413220b31054887b243d361f6b0bbd9bebbb5831f1d0aa985acc17661dcb0b3587924b52e1d930514ae1043e560b230ba9a91043f3a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9f16c8482a9c18cec5090af2b00238a1308ad3e7aa77c4174db90985e29eb2bb21308010f8e8258db0120ba905e2a5024152a169504ca8345c1a021701054e82cbc3e5eba090572829942cca62170b718780c60d616b30ea98774c2ee6172b052187c445df5ba09cd04a83c42fc99a0984b183294154a1ea50b87bd0243c9224010f59876cc3aa617530b6985cac3fa60af30bd585b8c15067def0f9c8290be8130963607882a0d56e19409bd6585e2410027acb0b5887ac41602ffb0ec04fc7c57fe20b2f04569f3d4191e1dc50552978cd801217e53dafa37c380131ee51b35bffc75e82fdb0dff8c20043e3ac3f10ad4876a43dca15e50ef2858746cd616b30f59826cc3aa617530469829cc2ee61d4b0b9587f4c15e617cb2aeba4fc575e21f9cc9f8c220c2e32773704bc70fc787a21f2f04569f3d4151e9df18ee282a94bb26cdf1a06ba37c62ccaa5b0faf8c5c543e2a28e0eaf8c341c2e0e1f0705b5833ac3dd61d9b04758566c6776cbb0f4f8c55f43afab4f168f8bc7c63d2ec3d1054b747c63e3a0963777882cbc3f3a08ad3e7a8772c2f9698f106477bbc610021f1d7578856a42c3a366b0b59826cc3aa608d30ea585f2c5896baf1854a82654115a7ee2f578f0f443e3a1f2f0fce822b4f9ea16690ee587f2cb7460a8f0ea98334c3b121dc5055285ba4bb260bf30ef985ec4b5c1b4f18f8e8258c154e0c6704569f3d43f3a0ba70ee585f2d31e31dc505528754c11a6170b0fd5826cc3b56524f1b359aebb41e377130b85703c617120a294db88206c18360b6b0fb585a6c173633bb0f649a7842de2571305488754c3e660acb30df824742f625cfccdb8c258d66e2ab718b71856ac2ea608cb23896cdc62ac60a930b76a95c42d36159b05b587bac180e1f071c588284c104608630b7885b341a460ccb0ec98234c12d5a571860082e2467761ec9054882cc416a257130ea98752c159616ab048e82f0c3f5a094d0bd8830a5bce21d9b04aa887fbbce30c2905cd85e6c3ed60aeb065d82eeca4de08b4eb38c772c2f96082b0ea98234c2da61f3304d982b4ceef99a71861b87a9d87a21636e538c20043e3a097d0bbe88f043ef60cfb057d82dac19d61eeb040d85c6c133616eb7b58825a42ad21d690f6b830dc3d4e16373d968ceec17f217576438827642b8a0ad70456932b390e309630539859cc3aa617530679826ac3ee64825292f85b8bff6361bf0f99822cc19661d530ba98234c2fa61dcb04d5821ac111608ab0b28aeec415ca7e5727d76eec63e3a09630bf2978fc3d4a5016e5d8c300417120a29047687b24123a0a910fd682cc503627636fed8c258c2d661eb304d9876cc3aa61753046985b4c2e561e6b0be585eac82ada5b184b185ba5f8c27d730b718780c18da15c32f58b26c68cae0a42c4d8c5bc5e3638eb10f946c6c6ba9e09637820824742b26172904b2606c616a269bcff58c258c3d4a16e30f2485bb415e24e9b4758d8f0c9135f6b18684822b4911271bf0ac487624995a08f10bd89776519620d170ea78319c3e5e170f0fc79518c13ee0aa50b7487e941a3209d90539879cc3aa608d30b598222c6cd617e4c658c258db6620ba70bd382a9c3f4e80b1055285ba5f8c25e333884a62c618ca90b10ea9855cc135616e33cad94abca49d90b184e9829cc17e6c4613f1e602c63dca15e50b0e8d9ac2d661eb304d98754c2ea608d304e9829cc17e6168b0ea58582c2f967e3d5b50aea83b663080114768f30417f2833104d88205c3bce17e7055287e941a3266af3fb160cc7c26285310ea985acc13560963749882a942dd271bb2f1985f95e082091d0ac997abc2dc5853184e9829cc17e6569b6498ba4c6121e5fe7067b724c6154afc610b748276491e6b6a1057b784c63dca366b0b59826cc2b661d5304698334c14e6177305f987d4c2be60b7353688243cc2560cf6d318c258c155a16ad05718209c2b2e093706578587c2aee09f955e8825f447821f7b067d82bec16d60ceb0f758206c2e360c0704cd85bac115a488938df856243b124cad0b47823c42f625dd90527a89842acef7d104468f30417f20aa50b7487fdc3f4a0d1904ec829cc2ce61d530ba9827cc141617f323279693c3d860d2335ee7df463c3a0acb0b6587b2c3aa6175304698554c2ae609f30fb985fcc3ce6a6d0d5e8e974544c2156742e882234191a0a8d0af7823bd87a30c010456859a4f8fe5c7f3c9e96e8cae6e0a91045d8562414e20b3105b582c848c11a5d18ee2956f42d1d85d1e8e8857943bca08ad3e7a85a3c3c3a0acb0ea98772c589671bae8e8c8684159616cb0f658754c2ea608d30aa9855cc13e61dcb0fb985fcc3ce62c4b04569f3d42d1e1dc55368c2a9486a5c6d184b1855643c4a1efd4970b61443b6ac8d1055685ab43d5a0caf716887be579a1e2d18446832342d1a15ef3e2f8559b79a31e1d0b658272c2ea60cd30f4582d2c2c660cab526885ea4ce2a1566d268c7c74115a629f28a79fb8c2ace6a4f052a97ae4bec1c8d184008258d38a2b951057c82c542ff21df95da885f843fc2081106248349c3d0e16470bd4932dc18660a330ea985d4c19e609ab0fb9a1d468bc253630b716ed46d01efc510bd4822b43e3a09630684b75442e861f43062b832743d3a7f9d05be9b264e2521e2aeea8c20043e3ad59104b4875a419ce169d0ace85d5c9e4a4201324187b2c8b0608d334016e546ec22f15106248349c3d0e17a90afc99edbe2a31f1d0f7c9a03df8a217a957288315c193a1e9d3fce82df43c5646ad04956b94610021f1d0456be9448d5e169504ca8345c1a021701068496893f4a31f1d067385a742b3a629f3e7a8235c84021ecb0469824ac16fa74e335a7b1144da9e0ad6fe28c5d9c3d4e0c67235767146111a0c8d0b46be14568a21ef94a286d1463d0e7c5f0be365146d01ec4513e2fba78388a316370f979afbbf0a317673e2f85fbbb0a3a191057c85fe43bf29991682882a342d1a1e66e828efe442f5217670f538319c3d0e1fa723576fe471722080104b185f843fc2) (ReplayFast.packedGroup 6 0x16250b34bfda42b6ec0e98f7e822b49b25ff698ec685634146e74130f1b7bda616aec3c92d5c73da63d42ab6905ab98f7458961dcb0be5820acb12a083704f08754c11a616d35c348269b56d31de1041b72da6192e8b698ab782dbd46d1b3698fbb82ddc2bce1d77433468da612ded168e1b4c2a7c124ae9693c9b87ddc16de08ad0f7e8298ce0ba0c07048382dac3dd61d6b0b4d82a6ce37e4cad0ac78253cd69e4200f4b4c7a84e46a63dd05b7825f4115a5bf4e8b4c20043e3ae869433485a54132a0c7704fc824bc10deb2690f508278418ce64b7210085f4415961d530fa5910947f458669d534827e42bf21677047b9b5c564d1aa69ee34b49a564d279370b3b6c9a6124ac8a8e934c7a8578d216772d5c825f4938a092539a66f1a7879263dcee34e498411ee176f0f5098f7458961dcb0be5820acb12a09e10ea98234c2da608e75c34c30cc13660ad330017a1a62ab21ef934af87895a0d2b0698ef0b1b43a0d3092f3acf641a610021f1d0f34825a42ad21d6905b487e1c19ce16e757d4c275c17ae0d370f9b82addaf53f2a90eabb06a43d4209b70f1287be553524f2532a88558419c27ff50eb5823ac16d60ceb0b1d8266c2e0e48891c58908042ac60acb04e58754c19a616b30505826ac2c661e490be8828a41a521791339e97c356d5217570549b3aa3d3534d5118046a6a62ff21df90f5385d5c12c64f2532419a78503520b1ce0d4e5aa564c181a985658754c2d660cf304d587924877e16e2e754c284c15ae1da532016daa62e4615f104a265aa78da21fd6f354c2234191a0a8d0b46858dc186e1fd70f53baaa62bc2632d593087894f8bdf2a98aacbf2a42d1a1fd70f538278564c2092551147f2a7e9521ec50ae287714136e0ad7046b94f0c3fadf4a9a7f8826dc3faec8a90f509240c8dc61e72c254c24743eda78d90b528570c1a25e8a98ee595d6c2f95c8a9d318a88a418ee1d5706238279c3f6e177724e2bdca3015309630ed9bf6c42da616651baf7bca614260d23370173ca613963f0964707dca77a5217a90f7282f946cd615a70b59a23243aa60bb7056585cac3f56fd29044683234151a09770f3bb0f451452097d35db9493dfb61fd29b1879f90b7a5385290f7c90804f28a4f2522dc82b2c3aa616b304d5859ac4f56604f04be946d30a53088d064682a342d1a09770f3b8569cb7461ef9451482c54d76ef6294464b0f44176e23c104e2833ec15f617b7067587bac133616eb26567d8a71192c3d105db825f447820aa5067d82bec81ae0ceb0f7587e94133616eb265685edb145371af34fe9ecb48279d229860392e8c3c0de229863697e0b44531f1d04b1827e547921d9d05ce82d0c2e861f4304618338c1a4e0c57064e87a75df92088d064682a342d1a16ef0bb3822b4b74688c90b348263c3b8a645905f98202c18161d53066985b4c2b161f4b04c585d2ca431efc98456b2f24ff3a097d38b6946b51192098f55e49b26411da1669058e92a642ece09cb345495ee357934719322c72f263bca366b0b59a23243aa6098f05f9991634793e2494ee470f26ae1a2c4ac1e4c258c2fca17050ae19a4db3b9389c905c38339c3dae5f9f0456a232411ae1dc5055290804d5c60acb0b6585f943aa617530b59826ac10d6a2c8c4e4e59241a1208010f8eadd2505920cc7068b834042e020a9d04ce822b51192170f055285ba49cbebac90ed485ea448021d5304e9829cc10c20bd8dd64d08041596575d31dc9ab8c3aa609d90f219ad3c2fca0c73043c85a634593096329279a4db0593225747a4bfd25b192ccc92d22a2325d191ccc9f264a5325a99288c90f23753266cd67936ca64da9148a6de4c9855285ba4e76e08010bf0820442d71d8c98bb9b7d243ee5e8c9840085ac4136252b6c464df3d4acba23c10fbd833ec16d60ceb0b8d8266c95e9ff4985f985fcdbe931d530ba98772c13561f2b182b63d2613667f8315356dd2610020963059285c943e4a08a505a38285c3a9e08ad74a4856a42f521fa7232e8a3b41a1e1f3d0b74a352458961dcb0ea98774c2ee60bf30f5c85ae4fec609031c68635263e3a439f1cc882b3c14061d8d2dd187e743b121dcb0bd88754c17e67f62f4a4d23442e161f0b06458754c2ea60cd30ee587dcc19562c4b2601976dc3c8628c17c3082b3c3f4e21b10ec69e4f42cd250b7184c659263bca15c50ee2b49251492ea493c9bb6926171e53c306877a926d48a0d4734ae8791b149317e7040b96914d2b9d2498b8794f0c3f1de249840082234191a0a8d0b46b96243e0208810bf087f8410220c490ee387a1c2f8ec3d104be88f043ef60cfb057d9ecb416d60ceb0f7582c5417f2171b04cd85bac2c8e80490ee29a914e37e1e46c024fde242bca6a4538df932b43c8e0d470b74834644171f78984b1a6e243b960bcb0be58754c2ea608d30bb982bcc3b568750cdc4c258c5896bd8905728599507121e03050185b8cf1b215ab1c249e6fb071315b918c8b26c37b131f1d2f1f87e74d37e17730fb98754c2ea609ab0f8587cad7761e589e538ba624159e1fa761e887b3b731316b5055a87954ccdde989c684abc241a128688c4c4e5a25e31371fd3f5f8234c13660b0b0ed5ac6c38313738b38feb59c458967ebf0469820cc13661fb305858222c3b56b1b14b44c5f943d4a1e4934f0a26c30d13b7097f848259c3cce1ea706338769d9a1208ad3e7a87714154a16e96a4485e9c2aca64193bee8e2c5e11248890b4d82dac11760c07055a8bc34ccddd489e24485f945c96745ad244cb7445895c4898632b22242afa1d7d16259e3643b964a49292772226bc66fc6140447c226c83215890604915dc2baa0aa3042c955db011398b104b17fc273e12c3d1778485fdb3e130bf77784c2fe4689daf098af2877956e129a716b846dc27e3e20aa6eb84c20046cd616b304d9856cc3aa608d306698774c14e6177305f987d4c2be60b730f1caf4242dd266f10b5c8310c3e220d0121a96f4279a12ad0961e8956f4191dad09aade82a3b9a1355bd05d36342734e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b98413824dc195ecdd8e8dcf1ae412de96a904e3879bc119e092f0f7c9d67bbd730b89635c83325a07215e6e75cc7be50fd18eb9e35c85b1c1a2e17170557b8563cd7315e16368ac9838d73089d0ab18757416ba175d0afe877f417fa17fd04098304c3c4e09270fcb8215c3e6e0bcf04d78307c3e3e0c5d0f2e87b8c3bc6e8b9044683234151a168d1fcb82fbc15de156f05b382be413f223bb0af082ddbd1731ef9632c855bd45d2cb392d5c825f50e7299592a088f7bc819a15530fa98754c11a6ef61062585cac13661f8b0481856d4b69a67913657829b4dd05873985b3a6ce42bc2659305bb66ce71fd21e250aacaa863967309250456a74e416ce6a9304f096ae412fa8fe90aac9108c17de7f033c44674e732b21ea17a9c8f17ca822c638fa9cc2ddc3dfab6392066bbd8484020acb0b6587b2c13961d530ba98234c19a616b305d982e2c149615d30655856d4120608012da69100ccf220c61365787f04104244830f24bf9643e51b639cb1c8a0c54c719639afa19950ce385a639977f9c70b8c73782330119057bf473c839451c82ac43b2e90390aacac9a4112d8a39c81c8556478be155305698754c2da6170b0415bb0e43c2e1657162596ae3d8731f1d04b1a10e4168617430fa18230c19c6091f0eb79efc5df9184399625b60e42b9e6c00ec1cd6ae4119e48d10f62b22a390730b170f8b82d3c2f5e9318e81cd830c88a19039dfecabf642cae17af0eb7b1b442eedbfd9855882c5c112ec6d104f36bf67efb21f1705a7a4c63efb30b897eec833243c2e0c970af3904b43c4a08ad22289b794d63260c3315c8305c3bf20be7055287e942fca170b0f858322c9d3e5bc2feecf77642b9ec758eeececda43c4ac6d104b7a05639bb3159705cb85abc183e1e1f04248868415961d530aa985acc78be38a16368855dbd3b396d904138289c2b2e0b97049b82cdc3b9e0caf0b578307c2c3e1e1f04248868415961d530b598772c98061577058fac1a4714196d9e36c831241a4e57b6e36cc7c7412c6c8d906a182d0c2e861f43046185c9c18ae16570b5b830bc2f5e091f0f8f9fe7412fa98d90eb78327c124a08ad51148e6dc11d6565d06758263c2e0e1dc51c58ba6a43c9eabc90476857c4953198d98bbb8327d60d21d6ee46cc20043e3adf590f34825a42ad21d6905b487e1c19ce16e70f6babea3beb3b359069287d1c142e1e170aeb8753c169e15cf05e7820bd0eb2c759b1cf87edb0eb34c0304678772c3aa6162f0b85923443d8a15c50ee2b692366b308014cac8320415621d8705738585c162e1d970fcb8295d72b2155904ab82495aab208ad044b75566112ec8a91cdb95974f28a17e7162590adb72b309e70b12a056332b3a95950acb056352b30c950b6385c5c2fae174f0557826bdc2b30baf68b468566f28a4c02e0acedd84e1718159b5f79d67bfcb3086505328593cfb6e0c0ef72cf39658cb2d168e72cc2234191a0a8d0b4687cbc165e092f75548319b8cb308010ad4876a42f521ee50af2b31642d8e0d170b8b85d3c155e09af05d7834042e020c671b50ac985d8b20c776368824bbd8b30925562ce0164125dcc59ffcc8556528b2e4590b0ba216328b31d97442c7916790b21f27052b8795c6cd609b3046985f2c589665373f2172167e0b28859c7a48d9abe0b30ab10ec387e5c154e095704928225d00b309e151147fe67cf320ab10ec38585c3b2e1f97052b8279c154e16250f709afbc8e3de79985c48d9ac2d661eb30ed98754c2ea616d30b95879ac2f56959904638245c2f9e0a2f05a4821dc10ce16250bfc87b843c5e2a6b04be8333ca1aa08ad23878273c109ad2e8caccea6642c4e1797050f8347c3ace1d770f70ac9858da2096ed4ccde155c9d20c0105c4824959d32c6990ed882ec410ae15e70b538325c2d121efd0bfc822b4e759ce998f9387ddc16de1efd045690254d846470f329b71a6618020b89594c828442c2209270f40835242b8e0a470456a206365338c990eda994dc8e1e097d564c822b5d9320b7705b39108c17ddec99ec28b22a35933156f3acf859db193353833f21b1b44eb3e7e42ca4cc3004113a0c950aca876543d8e0b170f8b87d3c3d5e15af0fd7a4c642b5217a90af2877946cd60a670b598754c17e68f49053b87b842c4ab2610697997143dfa72b7279a822ec2d761ebb05b582bac3dd60d07064d8781c3eb638b10ec48798c6e7a17b10f619c3332633e2e94e8cbf46414ce09e106977f46727d2b7e90ef0834bb3a338fe90aac878952ec25ab906008227412faaa190aca876543d5e15af0fd78557414ce0d2f0bfc99714199a1669065a822ec157616bb0f5d82dac19d60aeb0f7585a6c100e0d07050d8326c3c0e1f5b1c58856243b120a390b318f3043e8a1da30ac687634152608af3ecf85cbb54330b8965b4822b5c4320a1f068f85d253ec1e219fa0c9c2bdd832e86905b39108c17de7f032c447b066113a1563066182b0d86d1f419a04a9b97b68330c0105c4821041422161105648249c3e4e1e8106a48571c115a88195bb0911db103309870bfc859a4109a0d3130618206c18360a1b1d808762416d61f6b06758246c2c0e753cc7f4d6ae58792b7e9852387ddc14ee0b770af3875dd54d187e985c48558c2d9208c7048b87d3c2f9e0a2f05a48578d87d27937043b64fa6fb862c4b2a088d35b87d315590f128333c3dfa1de16a70822b4b572089d0ff68213555d250d50b6797dd43c0adae904e787a35d5d20cbb0b5d87aec3ed60aeb0f758246c2b761d7b04fd85fec3c0e1f5b0ab6b3ba43e2a0b150f31858e4167a0922e774c3004113a0b832b9b87dc412aa3fff04e0833d42c72171569308798bb5d366b7324797d8bd5d31e8d5cc46aba776c20867497485fe42cd2d2e98ac6ab98325d3741304e778ba63c5ea2e9e674bf3a385d30c970697a2da3f9d30ca7054f8555c113e171f0637a19a399d30ca7054f8555c113e171f0637ba1a3c9d30ca75930693a61802089d0bb48211c3dce1dd70b9bb3da5ded21559041ba5d84134e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175304698774c14e617730b9587f4c15e61f530be5be0942f3a0baf068085c05dcb20925562c89803f04bb025049298294f0aaf0254a4287ddc3dfa4094f812c2dbd5931b025840087c75804a09690ab482763804bc6595ee2824957f8b9bc543e29a7f451c2081b050d82dac19d6169b044d94f54995a088f40588313b0f8b1f1d05fc877ddb78b93f15c3066f178d721ea10b309ebd43bb20bd90eb582465a48a0b6b0efb9bd8410360bf956e26f717438a1dd57ae282785d589adc5bc419000c2eca3f2cfae2c3004113a1563635c8330c158609e104929ba8c14820c915762a47148bbe50d93d968253c12e280b13f4d6471617f2c0090b0768716113a15636b628330c158609e1049287cd55d8b16bb38d782bac2e2a1e07063175b178d72eac51cdb875ac2dd60b6b0f75822ec15f623c10b9a7ab178d72a3c9068aa28a3158b0c01044e832542b2a1d95056382c5c17ae0b4f0b5785ebda18a15e505f28d9ad29320d2f04d982784111a0c8d05468234d64c208af0b9785f2c115a1f3538d785fe417f20a770afbac3165896c008e862c7be526320d2f044683234151a08af0b97a751413c21669593082494115a1f350b5d9c6bc15d617150bfc82fe419361e07053b857dc2b12834549a2825f42cc61e63069187b0d1ef19345bdaf8213c3fe281f9275e60d162b8a1dc5042787fc49d799d45c6a282f1414eeb54506376351618dea5455aa2c57843dfa17f938d7822d34a8b0a7745bc9fafc11a6738b287e9c7f4fdfa08330fd98222c3b56be45048e831b5e0821e490bf285bc49096f1b0df22c23b4a8edde4584f0824957df1ee458f50bfbe35c8bc6b9053387d9c2d4ea3c90f50822b4736e08eb0b759597419d61eeb05d385c1c15f638b111e0ba6a4a69a535b0bd37491610021f1d058c85c64c4fdc2458600822743cd217690fb4823a419d21787042382b9c3dce15d70beb85cdc3d6eba8505abada14106e15b73d4d825f458961dcb05e585f2c3f961d530ba98234c19a6177305f985c2c15960af30b05826cc3ae61dab0ef9a93a4111a0c8d0b468310c10861e3704d3b6614830a51530b34b1ae53b0a0cd729a99652c3eaede050b6b98b4cdea6cd8505b5856942e360c073255856233b0b795b0b7482a9583f1cd85e35c94d4dbc0a16d737a982dac2e3615db0603856243b0a08233255766178d7216e504f2877142b8a16d9046c9061419ae16d728a9859a4a6a662d337a99652c16d61f57040d825e413220b310f08876e36d0b1ec50adb9ea6c144a082516258335dd15216d6dd42c20dc2c4aaa850b46a93a3550b0b8904d390e442ff208390aad82d6c16d60ceb0b4d8286c6776a4e9044683234151a08b10f1b828dc3ea252630f64752178d72e6b8ca42f1ae58da2c8a8d242c34bc199e15c705b7825bd5931d8858aac827e4199ed1f9044683234151a168d2eab859bc14de15c705b7825bc138e08970697ac9854c0a097d1625855f43afa0c4304218772c179617cb04158754c2ea608d30b6985dcc2e160acb0fd585ecc15e6160b0f35826cc3ae61dab0569a54142dca09e50ee285b6411b2088f0edc87ae42cd21e115b90878e32a0b16696b028223d6c0a171505fc877ddce42de050627bb81416d60c0721778258c2ac6c6b90f528e2842dc67b9f6af882a4dde51de058fd283464ca75ee05983585f943d4a38a10514a91036c0be72114707581709520aa5782085f934c0b8a050ee2859a5fbf20aa52f1982fe42fca1df70fd2a07e3140b088f0b34b1ae5d80a0bc50ae28313cfdf66cbf0b8a8785417f249e70efb7b0178d72fdf90b8a830543c2a0bf90efbaade4bfce0c4f3fcbb3ca4bcae71d70f52a02a4714269e10514ae105abe2091d0fd6a3fe416d6171b0ecd85a2418123f2d059889e8c1322b44169fc91e8b1ff30c0105c4b1ae43ad6169b0b2d82f6ce5fa1ec905cd82a443ed67947059887c6c181209915a2082905a7f35e3f05d9859043aa63be5058c9179bfbf3c6b914708206c2c360b6b05758341c127638b13f7d9ce2cfd7eb90978c48234c3bee083304d987ecc11161dab0bf283295fd6208950ab28313ba3f315c704e38225d85d1a1f9e75c878bb83f30c0541e4607e6154acdf0ff7cf69e564c1bef985c4a79e502f2de79044683234151a168d767c82ac4199215870b738785c2bce09f9657cb1ae525f2a2f905e2b062395f3c6b911e087dec16d6171b222864be78d72ab79517cd1144dbca62b9358c82a942dd2d489060b7b3e617121563635cb22a42b5a1dad0bd68278c17c61d670ef7833bda452793d51bc82c542e2a0bf979bcbaba42cc608bb065d82dac3ed615fb0adda7de483463fff04aa82dd33ef3089d05c1b1ae410fa1d82c7bcc258c589608430ee582f2c2f961d530ba98234c3f561e6b0ed5b88a4e55e16e2d5bcc2f1572128b79eb388b12be6f3c6b90bbe833f531c21e35527068de61802c6b954bc85df419fa23c10fbd823ec15f60b6b0fb587bac13761fbb0b75ae5e4192298e10520878d4ad45b979e35c85cc416ea0b513c376a5e78d72eae9045d82dac3ad6a178e8bcdeb2d1311917986009e4e4bc59a1798600859a45dc18179e35c832b4172ea630ef3cf39e5ecf19e79e35c85c5c155ec8a8e73cc2e1c3dae9068fb3ce59e42bce09f94d3c659e78d72c8a906138765c2b9e1d7704fca3fa3b4f3c6b9723c669e6156215870b738785c2e2e0b9747f46c9e618020b89635c855651b7208c906648561c2dce171705cb826043b02b261523cb7ae415f217f90b53b91e7f472df58d23cc22758d72088d064682a342d1a09970b4b8325c2d4e412d0bfcb3ee4117616bb0f5d82dac15d61eeb0fbd8341c3c0e1f5b1c589a6b4b0b9cfb9844e8558d8d720ab510608575411ba1f7b047d833ec16d61f6b06758316c2ab60c070f2d85b6c19b61707051c858e4127238b10f0c8798c2cc60823050987e4c19460b9316b5825631b73e9b9069285d1c2c2e09d70ba78773c3c5eceb9054685a34199e99b98f7e94353d373c6b95930b1b45a371) (ReplayFast.packedGroup 6 0xa270b9387c9c3d020d490f7cb5554130e17a90b46ba7643d42e2e90492ba55568320a46eaaac57454aaa09e10ae369557c9d2f155632c8249512aa08ad54aaba5562ab28fe8d4aaf1ae510320a46c4aaf62154909f155844683234151a1fc705e38571c113ac6b90b34822b41662081b050d982f416d60ceb0aea87dec157666a3046e79957e4aa0ac70f8b82f5c169e16af0f5785ebc3df294990b46a2b1414cdf2558f8e8258d8d7294550ece82e741a8608e306938595c123e1ef96a2a85ea42d1ae9d90f50be8e564c1d455d85285d9b28ab0c0105c483425c72a1db105d8833242b0e16e70f0b85c5c172e1e570f7cb01542d4e17a90b46bb91591b1c055e35c859a5d72a088d054685a5c192e09e1593082494115a16890b8d8326c15360b6b057587bac3ef60d070b5d8241cb0c5eb95e32c8555c124a9395064b822b564f2de44c9cac2784192de395fd4a87be410021f1d635cb265412d215690eb482da4170e0ce70f6b824dc1a6e0ab77ccab5ea42f5291250f537e656191a0a8d0b46858dc186ed0150f53726573d2a0cc70ea7832bc155ede95064682a342d1a1f2f0597b405418cdde95e32ca3ae33d2b0b1f0b1785c7c12ae08a76b4ab1965c5d1d695864682a342d1a081f04f7b405411cdfa958ab182495992a1fe305938295c156e082f05d78787c3df29c950ae8b7254191a0a8d0ff7b40543ddddc95e32cbb063392b1f670bd485a35d831cc95ec8a87be5492a09370f5385ea42d1ace78d24aed455512a90950ab385ea42d1ae9d90f50a26e3512b0c670bd485a35d3b21ea14a42824bb212bc6b9798a82a342d1a5d570fd382a9c3d0e08ad4a428e6dcf0aa08eb0b759597419d61eeb05d385c1c15f61dc51c5888f055c8ae9a91b3585e9c13667f8340587cc57862a1e870bd4ba7643d42948504e370c57ba2a1fa74e8abc8542b4ddd158bd4be4533a2bc65968fca52143d42e9d90553af1a36a2b0cad061382abc3ace1ef90bd485a35f22bdf590f50b69e3b22bc6b90ae8859a5942a0cad06138765c1a6e15cf055787be5d42a15595d0a82234191a0a8d0ef7833bc12de09e104569e4f4a8c6de450407857946cd609b3046985f2d6189ba15e32c825bc115ade44f50ac75dda90aa484e50aea895a42a8be4f90af1ae4d01e8158e90af1ae42ab209f9700a876a43dca15e50ef293fd5582a0caf562c6b05610021f1d0f37be05412d2156905c38339c3dae09d93dec8d9abf02b09c7580a82234191a0a8d0467829bc2cdeada562526c056119ecc58e80ac2bd4131ab3e4f00afee958d721fd773f285b9413caac5904e3a0e94112ecbe5044683234151a166f40f2829bbcfcb09c70467824bc112ecbe5044683234151a166f6fb2829bb97cbc6b9553462f96f0aad1b90b3b6cf963b6a90e50f62877942dca09e56ef28787da74a0b1eeef2eb794105e83a50b176b7963e3ac6b97cf285e74198e0d170ed782ebddcb20c77562c821bbf3cbd9e564528229bb3cbc6b950f2a0794156ece790febb9aa43aae15c50ee2bdb94136da1e586a1a4294193d81e5c892abb95e04aaa25571287bf43eedaee58ae287715e5caf6e5844e8558c2cd209e15512822b4158616c31e4e8253c181245df366f8305416d60bdb05627cb978d72d8850b349ebd43ad6176b047582dac3ed60ceb0ecd858ec10b6099b0b838225c189e088f05b78e2c4f0f60bf90efbbc39458961dcb0be58754c11a60acb04d99cbf47141f0e5bf9f9cbf5ffe238a0c872eee95224a0d090b3482495beca0d43485277d97914a089d0ab1bee9552ca09e10456aa89419860ac3052b82adc105e0baf3751abb1596ca097d0f7eb4d943eedcb658600a8494156a09552a5474d978d72b565040d8286c16d60ceb0b4d8226c2c0e4cad29ea8318c129e158f0b8a948eb6acbf5f12a318318c2c1e0c0704839ed7c16d61eeb04a785a6c15364cacd4b2ebe942ab21fd70467824bdb10a1ea10bb085984f5ea1d6b05b58206c3b3616fb0603a2994a37a4143044ba919550caba650bf2b819414520a651f969464b74cb0ca57032828a594ca7b197e3272996154a088ec532c2a24112ea465563283295c0cafc650565a922550c9fc658514823b4ce7a3f2d2e7e8247358cb17e5703282994145271e10efb8fcb417f21f30d232c5c2c11161d5304698554c3b961e731625a6f1350cb0acb0f658754c11a615530ee5879cd3789e0658f2493fd42d6609b30ea98234c14e61f530be5a6f135f4bc6b96bd282adc3aaee6a9673c75e978d7208cf0b3bbc0941a2e0baf772c7ee963c3ed3a4ddd2c56a43b520ba90f7285795274a1e1f058f82495a74baa250f3764e97fb4a082f0b1782495074baa2504677f697894a676d4892ab694d48a09c6d6d2c2494115a0b2d6ad287f5df449d5a5840087c742ab24ff54cd2825a42ad20ce713e382763334bc6b9044b824bc16de1e490b5987acc136615b30ea985d4c11a60cd3053985dcc17e6172b0fe982bcc2c161f530af985f2c16e69bc543e28a38410360c1b050d8586c16d61f6b067582bac1a36169b0fcd8236c13b60d0705cd8296c3bb6089b049d8e2c54da208050447b0024f0f6093938f0877dc189e1605393db98044d21c4a5f852a4494124ac8a57052ae89412faa1257b1272296164eaa2504e37c2961a86b0a5864f82495214baa250eb778297014a0ce73bcf87923014bc6597a928255410020c01044e8558c13c209254a428330c15860a5705d7abb14dd461e49052085acc136617c105a8877543aa608d3055a829cc3ea6097d0f7e82a043eee5b29048c970fc669a094f0bf8a02c42b1e91c52afe7d496112e092f049287925e04a16b30f59826cc9fea1d530ba98234c14e617730b9587f4c15e61f530be5aff13224bb26104f085dbb424b089d0ab18249413c2aa250b5a8330c1586aec4d712c2494dae240954a427d8978d724ff504928271df44a0ab70eabb9aa5d521fa258497bc093744bca25052b82494112eaa2584f0a5213944b08010f8eb1ae43c9216b30f59826cc3aa6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1dd70fa7828bc2b8a1dc50f1785e3c161e08ad691496e8c3cc6166305518288c2b12666f046e83024c2c5ee35c96aa77558d7292d504638245c3bae1f4f0517ae624ae6e08bb0b5d82dac15d61d6b0bdd82dec2bf61e0705c48558c3fda92d50b6487d242fc60ccd05f6878bc18021563496a834942e8e08c70b0b8245c13ae1dd70ba787d3c3b9e0c2f0bf18798c2cc61ec30691a7de51ef26dbf3daf8290503f209710587780d725aa0d250ba38585c13ae174f0ee7830bd56f1efd5c96a834942e8e161704eb85d3c3b9e0c2f68bc79f5725aa16690f17b1ae525aa08c7048b8775c3e9e0a2f04569e4f522f248035cc474f5725aa08c70eeb87d3c185e0a2f0af0ac9e525aa9dd58456878bbdbabc6b9496a834942e8e08c70b0b8245c13ae1dd70fa78773c185e0a2f0ad4876a42f521ee50af2877946cd6c659043385acc3d6609b3044683234151a1e2f0ea985d4c11a609cf0b678333c115a0a730bb985cac3fa60af30be582784f27a54630f7bbab5533720876f56ac7c7525aa174704eb85d3c185e2c4b6de264b561802089d53aa831043cd217690fb4823a419d21787042382b9c3dce15d70beb82cdc2e6e16b70f5b856041702165d0f7cb09142b5217a91b358269c136608d30be5b9d54a2a6c6b957aa82234106e41850adbb03a416ae2c4b2d8d6bd571e920b571535825f4106e41857fb49364bceab09250adb69d5618020b89732a87e0410820be105088584415921d870fc387d1c2d8e) (ReplayFast.packedGroup 3 0xc2f051782d242bc6ceb4cf5ae4b5410cefab5475a73ad787d2e2e8c75ae4b541a4a17470b0b8275c3bae174f0ee7830bd43f1fab5c96a82234191a0a8d04e785b3da7aa087704f0830058d7292d504638245c3bae1f4f0517bb4d412fa98b50ae2877143c5e178f058788f042cd208ad224e825c415f65ba30f75856242dd67d58cc5af7cd525aa0d250ba38585c13ae174f0ee79fafc11a6083304d987ecc1116738b77ea77cd725aa16694eea830058d7292d5069285d1c118e1617048b8275c3bae174f0fa78773c185e0a2f0f1788f04f27a5ba3224e82beca8c615890f7587bdc2dd67b5f0bc7a07e4181259b105877b4d725aae7d5058a85c5417f21ef7701abb8d4113ac6b9496a8231c122e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd250ba38585c13ae174f0ee7830bddbaa0ccf4f5a85a35d3b2f9b5043b95044b571f9b585c48558d8d7292d50b64834942e8e08c70b0b8245c13ae1dd70ba787d3c3b9e) (ReplayFast.packedGroup 0 0xf7cbf6d4124a1e2f496a7f6d725aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96)) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 28, 45, 65, 72, 85, 87, 88, 97, 106, 113, 120, 128, 153, 172, 193] := by
    by_contra hno
    have : (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 27 : Nat) ||| 2 ^ 28 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 153 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h27, h28, h45, h65, h72, h85, h87, h88, h97, h106, h113, h120, h128, h153, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b13 b14 b22 b32 b36 b42 b43 b44 b48 b53 b56 b60 b64 b76 b86 b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

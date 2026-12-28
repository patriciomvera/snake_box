import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,false,true),(35,true,false),(41,false,false),(48,true,true),(31,false,true),(7,false,true),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(35,true,false),(41,false,false),(48,true,true),(31,false,true),(7,false,true),(31,true,true),(26,true,true),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 114910844559503) (leaf 114910844559497)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 127005875364007)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 57727112241189)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 65425170161715) (leaf 65424633258023)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687948871) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 52232238784583)) (.fork (leaf 61028331806791) (.fork (leaf 52232238784527) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 51133264076869))) (.fork (leaf 64327403610133) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 65427317923927))) (.fork (leaf 52232775720983) (.fork (leaf 48934106488855) (leaf 65426915254295))))) (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426865689))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776))))) (.fork (.fork (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))) (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 70926084186217) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300021)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4260185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 11545744547843) (leaf 108312969388163)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 111610833232003) (leaf 114908697043081))) (.fork (leaf 98416693764227) (.fork (leaf 15944596496389) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 47830433718279)) (.fork (leaf 30238650327047) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 13745439023113) (leaf 18143619768329))) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 1812094987) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 89464347790445215167578120) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 61027123585063) (.fork (leaf 33538661834789) (leaf 33538661834773))) (.fork (leaf 64325524299797) (.fork (leaf 93091568025198314593337380) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 106115288719541) (leaf 136902151184567)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 4362592305) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 12953575601) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 47834057990151)) (.fork (leaf 128106595147973) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 61029271347279) (leaf 46734814781461))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 66526426882073) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (leaf 67627146567755) (.fork (leaf 148706731317236538923385004) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 113643749955258445950812216) (leaf 152334099125940578825339096))) (.fork (leaf 8389615723) (.fork (leaf 8523833459) (leaf 8523833451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255266875)) (.fork (leaf 17114816747) (.fork (leaf 4243715) (leaf 4309251)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4243739) (leaf 4292909))) (.fork (leaf 4292911) (.fork (leaf 4243763) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4276535)) (.fork (leaf 4325687) (.fork (leaf 4358455) (leaf 4260161)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4342101) (leaf 4342103))) (.fork (leaf 4309351) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4489629)) (.fork (leaf 4407719) (.fork (leaf 4473271) (leaf 4424121)))) (.fork (.fork (leaf 4473273) (.fork (leaf 4407755) (leaf 4440525))) (.fork (leaf 4489727) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11543928876))) (.fork (leaf 11678146606) (.fork (leaf 483347) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 12550766636)) (.fork (leaf 13087637548) (.fork (leaf 13087653934) (leaf 942139)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14698578004) (leaf 38253281302))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618)))))) (.fork (.fork (.fork (.fork (leaf 39327498320) (leaf 39595999320)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 5292603)))) (.fork (.fork (leaf 5374599) (.fork (leaf 44162933309) (leaf 44834103871))) (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 46310679107))))) (.fork (.fork (.fork (leaf 5735091) (.fork (leaf 5817021) (leaf 5898951))) (.fork (leaf 49129595467) (.fork (leaf 6079197) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.holeEC 4 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scStep1C 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scIncC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1fec0fed03f686fb02fb603ec1ded06f6817b067b704f600f687bb41dd80ddb0d76057680bb439d819dbc09d811da00ed0fb607b6c0ed836da0b6d01b60eb6e0d6c056d04b6805b079b60e6c066d0d36829b009b7c38d818da046d04360036c3f581f5a07ad0dd605d6e03ac1dad06d6816b066b609ac01ad0f5683ab01ab786ab02ab4055a1cac0cad812b022b4015a1f2c0f2dc0e58365a0b2d01960e96c1a580a5a092c012df878b038b40c5a1a2c0a2d808b070b4185a042c082dc00583f9a0fcd03e60de6c1798079a1dcd06e602e6f0ce604e6807343d981d9b03660d6682b340598399b833301334119a00cc1f4d83d301d343698169be034c1d4d06a6815302536014c1e4d072681930693705260126871341898089b0426002687e341f180f1bc3718171a038d0ec606c6c0b18131a018d0f460746e068c1a8d054680a3072360c8c048d04460046fe1f0c0f0d038686c302c36030c1d0d068681430243700860f06838340c18341b05060106870341818081bc1018001a1ff507fa03fac37e817ea03f50efa06fae05f419f504fa807d07bd60ef406f50d7a82bd00bd7c39e819ea04f5047a007ac3ee81eea07750dba05bae03741d7506ba815d025d601741e75073a819d069d7829d009d438ea0c740475821d001d43f6a0fb407b5c3768176a03b50eda06dac0b68336a09b401b5f87ad03ad40d6a1ab40ab580ad072d4196a04b408b5c01683e6a0f35039a0d9ac1668066a1d35069a029af049a009a878d41c680c6b0d1a051a808d43868186b810d020d4006a1fd40fd581f506f5417a807abe1dd40dd502ea86750275601d41ed5076a81b506b57056a016a8735419a809ab046a006a87d541ea80eabc36a816aa03550eaa06aac0aa812aa01550f2a072ae06541a55052a8095071560c540455042a002aff0fca07ca81e543728172b01ca0eca836540b28132b806507a541d2a06941a9582a500a54392a0c940495e089400950f8a83c501c561b140b15018a874503457028a048a804543c281c2b030a0d0a828540428382be0c140415040a800507f960fe407e50df282f900f970ef206f28179433c813cb00f20f7283b940dc835cbc15c805ca1ce506720272c11c801ca1f6507b203b2e1b640b6501b28759035960564096500b20f32fc1cc80cca1a6505320132c38c818ca046504320032e1fa40fa503d286e902e9603a41da506d28169066978269006943d4a0ea406a586a902a94054a1ca40ca5c0948114a00a50f920792c0e48364a0b240325f0e920692814941248024b0f120712818943448144b808907094184a04240825800907f141f8a07c41bc5e0bc403c50ee283710171619c409c500e287b103b1703620d6282b140588398b06620262823100317f0fa207a281d143688168b01a20ea2835140a88128b8051079141c8a06441a45829100914388a0c440445e084400450fc283e101e161b840b8501c287610361702c204c2806143d081d0b03420d4282a100a17c3908190a048504420042c3e081e0a07050d820582e03041d05068281410241601041e050702818106817828100814380a0c0404058201000143ff20ff807f9c37f017f203f90efc06fcc0bf033f209f801f9f87be03be40df21af80af980be073e419f204f808f9c01f03ef20f7903bc0dbcc16f006f21d7906bc02bcf04bc00bc879e41cf00cf30d3c053c809e438f018f3811e021e400f21fb80fb981ee06ee417700773e1db80db902dc866e026e601b81eb9075c81ae06ae7055c015c872e419700973045c005c87ce41e700e73c3670167203390e9c069cc0a70127201390f1c071ce06381a39051c808e070e60c380439041c001cff87f603f640fb21bd80bd980f6077641bb205d819d9c13b003b21ed9076c036cc35b015b202d90e6c066cf026c046c803643eb01eb303ac0dac82d6406b03ab383560156412b201581e5983960196434b20a580259f0e2c062c8116410b000b30fcc07cc81e643730173380e6076641b32059819998266006643d320e980699e1a980a99014c87260326604980899004c87c603c67038c0d8c82c6406303a33068c028c824600467e1e180e19030c86860286602181c19060c810602067000c0ff483fa40fd037d305f401f4877a41bd00bd3c33d013d201e90f740774c0dd035d20ae901740e74e0ce804e90474803a07da60f6807690db405b4f80da075a41ad205680969805a079a41cd206681a69c14d004d21c6906340234c10d000d21fa907d403d4f0dd405d480ea43b501b5302d40cd4826a403503d5383aa01aa435520aa802a9872a032a409501153f802a07ca41e5207281b2982ca00ca43a520d280529c125002521e2907140314c3450145202290e140614f02140414800a43f901f9303e40de482f2407903b93837201724339209c801c987b203b240d921ac80ac9f01640e64833240990119300640fa483d240e90369382d200d243a920d4805498252005243c920e480649e1a480a49012487120312604480849002487e203e2703c40dc482e2407103b1306c402c4826200627e1e880e89034486a202a2602881c89064481220222700440f8483c240e10361305840184874241a100a13c121002121e0907040304c3410141202090e040604e04080809000487fc03fc607f01bf105f801f8f877c037c40be219f009f1807c07bc41de206f01af1c15e005e21cf106780278c11e001e21f7107b803b8f0db805b880dc43ae01ae302b804b8805c43ce01ce3819c069c414e202701c71831c011c410e000e3fc3f601f6207b10dd805d8c07603b620db102d80cd8e09b001b10f5883ac01ac61ab00ab10158872c032c7812c022c401621f300f3181cc06cc4166203301d31c1a600a62093100980f18c1c600c621a3105180118f870c030c408620830003187f403f440fa21bd00bd1c07a03ba20dd102e80ce8c13a003a21ed107680368f0d68056880b4439a019a302680468803443ea01ea381d406d4416a203501d5183540154412a002a3f0f2807288194434a014a301280e288314408a010a3801407e441f2207901b9182e400e443b220d900591e099001910f4883a401a461a900a91014887240324702480448802443e201e2303880d8882c400c47c3a201a22051104880088c3c201c2206110d080508e02101c11060881040204600101fe107f081f806f8782f800f843bc20de005e186780278403c21ee00ee1c0dc035c20ae101700e70c19c009c208e000e1fc3ec01ec207610db005b0c06c03ac20d6102b004b0e01601e6107308198069860a6002610e308318011878218001843f420fa007a186e802e8407421da00da1c0b40334209a100d00f50c1d400d421aa00aa1f01500e50832840940114300500f9083c840e40364382c800c843a420d2005218248004843c420e200621e1a200a21011087080308604200821001087f003f0703e00de082f0407803b8306e002e0867002707e01c01ec1076081b006b060ac002c10e608330013070460006087d041e800e830da005a080d043a801a83c0a80128201410f200720c0c8034820a4101200e20e0c4004410420801007e060f8007810dc005c0f80e0076041b0205800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31498f798796a42932249062f4f926132616c504224d9262f121fc9043d87d6c14760ad09124c29b470913c498fa1827e258931fc90668838c2489322f1059d4e1267e020a75066d8351a4093168706c382e1c16b616db04ed87eec167617271a804f6262f1217490668838c416763a610b6d8822243130d1d04e94fa2655121ed51c78827143f4609929544c214c11ca0b8504e987f8c13253489842985e4c172609331844c7ecc13a5208986c3823943da92f098f4d82a4a6e130d8910f08fc0276130c010bc48356c3f763d098fa085a443f913509860085d6c1c0e1f41041087f042f093e098651835725c130bed04e94d8263cd60bf306d54e826496217c29504c7cf410360c1b0f79827cc17360b1b1c484e0262ce239e09404c59b43fbd30098568820c240130b89047485da4169137f18f5d82d6c1a0d3bf19fc08262257e329f104004cfc610021f9304e5827ac1aba2cc10b818a7c676620cf898f8c7e4c1a060b030f614bbc6189a0d349b78c328c129926f185cc878e275e30b5906a24abc6151608889978c8604153522f18b6d82c9a79e30e150704825a269e30d4b0b1c493c613221f409c78c5e2410a60e15048a87f2413a6167b04ed87f9a76e30b5b04f34adc61706165299b8c36e43d863d719f4087b2a5ae322b106ae87b0c496209ea94b8c360c2ca531718f7989cc242e30a07070382d6c3eb61fbb04f387a1c78823c309138c5e0c3d853c718f998274a58e308010fc987a042de629910f798340c16060d1b0f614dec616921fe5062a4eec657220b51067c4cec61b060a3291d8c200442421e8096d8c356c11b60b5b066d8389c17ce338090d8cc3442ca53eb184f98326a5d6309f3060d4dac63ffe0d5704c687b5a556309f304d54cac616861f789158c7e4c1a862cc11a58ccc842ca524b18f798346a71630d3d0f1e8c2c62d2620b19a0885f0a7e63175b0fad82aea6e6308db0fa049cc61a961e389d98c32843ef12b318f798232a66631ea9049d87d6c12f52d318fe487b5473421fba9c98c5e241a0a17910498878ec12760b5b0fad87eec12f62c310fe4488c619b608da9e18ca0043da92c3186f687aa268631f93054985a4c3cfa0d63047c8272c1b961ef304f98db442f36399099e8c7e4c2de60df30f7982fcc153636d10fcd8b64263a3165306b182eca7da31e810bb882d226da30d1b054d87b0c18fa0a929968c7e4c41a21ec3063e8290c152638d18b2982a6c61a31ef305cd483463f260d1b0b8d87bcc17e60b9b0f4d8594c1ac60a929ea8c7e4c2de60df30f7982fcc1a360a9b0fcd87b0c5ca30a931b28c32cc2ca526518b298202c18b52a5184f985e6a64a3081506a1833e413960dcb0f79827cc1a360a9b06f587b0c5f2316930b1e835724f230b910fe44ee463de609ca95c8c32e41271339185c487da416d20b4896c8c2a4c2d260d631cc8c2f4c2ca529918fc985bcc1be61ff30f7982fcc10160d1b054d87e6c3fd6169306ae858f42e4638918f618a2461a8616529848c5c8c2ca5209185f982faa7e231ef305f9827ac1736171b11e04ac462f3a09bd1e8848c4610060b3e9e88c2ef43e652d118f91828ca6a23080106f985d2c73821e809888c37641789211184f5835727c230b0b0b8587bcc101609eb05cd8226c4781221186ae8f0463de609ea9608c20542ca534119bb087a6a48231f230b494e0467fc2169a9408c7bcc15353011854d880463de60e2a9ff0c27cc2cd52fe184298330c524127e18fc187cca77c30bf30ba5858e267c30b3b1d3085b6c13da35e1859382e724bc30ba104c44e78618f61fc894f0c7f2410d2083090f0c336c1b753ee186d0838c25dc308530fdd859ec16b609db0b438389c3fce1ed505ce8367413da3ba09470cc6041ab930e18f4a878e241c31e390be18bd862e96376185f985c6a4ec326810fe44ed862f120853063d8261c1a4e0be7195087f241b3a1e690b8e87b542e6609d29730c2e74538209fa9330c261c3da93a618bc48214c3c760b3b05ad85b6c3f7609e7059387f2413a6171d06ce4fe8619b60d3a97d0c2c5413a537a196508336c65413ba185398274a57431789042985c743cd209d30f6a8279c73430b5b0b434a68619b60d2698d0cfa842f1121a18b8e8274a7d430d3b063d8349c14621fc90b348367265430d2705f38a00417392ca18bce8329c15ce083d1450c264c2efa17929050c2e2418aa17a90b844dc863f2639811e6085f0a564339810b294cc8617d60bf30fcd4f4862daa28010f4e8279c72430b5b07134a4861c660c429890c2054176521218fc985bcc544224c09b10c7e4c1b162b411510c7bcc1a060b031b004f0862f3a08bd0f5e85e4a4843081511c04e086102a1f789410ce60417863ac10b4a85e6c10b609f30bf98372c15962e8091e0ce60443813dc18bf885c5412d135c186f2830941a8939c18bac858e253831f5b04934c7063eb60e0690e0c7e4c75820b0316608d6042ca53ac18fc98270c17860d031e60c35cc2ca52cc18fc982c0c748124c18fc985bcc1be61ff30f7982fcc10160d1b0fcd87fac42812b418fc98362c1716178b0f7982fcc10160d1b05f58316c428339810b29835cc6b020bc31d20c790c1ab92a4185c487ffc3e3e0b489e20c5e243dd20be90fe4491062ed21e510f684a10611d20d1104e84810616860bc29fc0c7aec1b760b5b066d8279c1a4e338194008367247030b890fc9825242ca5358186b985a0c2f85398184b98350c178531818f4185f0a43031ef304b54fa0613e60b1a9740c24e43ef1368186a887a024d030b5b0fdd4ea061aba1e810ff58202c3fe53c81845482e7259031e8304e14d20616b60cdb06ad836ec61031f410404826227e030be7140088c026e030c01046d836ec3e821ff104c448c061a760c7b06938d40612620e310bc483674173a1669055487f225c030b5b06ad4d8061a3609c29300c349410061e389500c59943f8a0c549100c79c43e813c01840285de25803081506a182be248030b8304b2836e2500308530fb9833cc13a5) (ReplayFast.packedGroup 6 0x22a50f6a4eb9613a617150f6a4cb964ec216869172c7e4c1b16178b0f798202c1a360a9b062d8b94417853f65965287e4a5ecb1f93041987f4c61613b658fc985acc1366236585498d04417852d6585fc87be419fa1f429cb2cc594180129658bc18e99262cb0e3104988234449e12e6585cd8d99649620bc29332c5df410793a658be18f5c42d7132658600838c451f208d10fa04d1961a2a0cd10f6a8cfe41c6130658fc98362c2f161ef3040582a6c18b61693054987c8c5b493da58b398274a5b4b0b630b294d6963f263539051c8352c16961ef304f98272c17361ecb12a28594c12ca37589152c2b9413a53ca585028a292594b0d1b054d85f0c17a616929452c22347a4930a585f3882965c1232a09f92c5e241ab608db05ad8336c2d0e32a11192c5aa43da93d25851c8b4963f260d4b0ba587d2c3de60bf30bf982e6c2e36099b05e185f0c2d260a9306598e642784b097b0f544b0962ec616529a12c7b2c7d0217c29c12c5e2410a616a90b728ff164312099c97e2c5ac42ce20d0f071288b12578b0c010429821b47e721f4105388362461f21ebb1fc082fb416b60d1d10e44db162f120d3b063d8b122558b0cd10fe44cb1612860bc29162c5a8c2d2609851a62c5a6c498b09f306154e3161b0617c29462c30042f120e3104988234419a23d0893a2c26241b122b458600838c412620ba10fe087d026a8b165312a2c350c70413945859d88bc4173931458b3682a7477093e458600826241b120df111004e9162e36244505f982d8c5e113c45863e83572588b332106ae4d1162d7a083c9222c7e4c1a36171b0f7982fcc17361e9b12088594a4f0b20090f684ee1619e61e5505aa8235415aa1f731f424d6161a363b91047c4e61615363f110f4d4c616184a0ce305494fa16180217890429834fc610a1e3f04e98279c16b61e3b0f5d838c412620869133c4c2163c7e0c010bc485e7410a609d310b88279c17ce0b5b066d878ec2e761ebb0f338236c1c621f510434832241ae20c5f0fa082c6411320cdd053187e12580b3c211a02c798c594124058bc48ed8419b60dbb04c4829a418d20d9d0f6a8efe62e4e09db05c34cfe61b0e16db059d4f7e618d21ed496fcc29a41b3935f98bce829d43efa0d7494fcc266c2d2531f98fef832b4107d3ef98bac87d6458e136f98bc48356c11b60b5b066d87aec1c4e0c7b06c48efa4173938f986de8210a51f31e9104984c3e61b1221e119504fde61802166d06c4826241b3a0e210684830b414e93d79842987eec10f60b5b0fad85a1c1c4e0c870f6a8367414e61f14933cc7f0419113a79860085e2410a60cc3115c87d043d2209310f1d824ec16b61f5b0fdd833ec537209fb0fd387f242e721e530fdc829e414e216591c988210a53731789042987eec13ce3b090fe48274c12620a7105f68ccc24573178906ad8236c16b60cdb0f1d831ec12620d910fe44fce62f120853046d8b6c419b60d1d063d82f9c65422e090fe44d4e61a0a0c0e929cc3414105d3939854982a6c3de60bcb071582c1416893639868282a5a4c731f9304118308c17fe0b730401834941bca0b5904498c044643130398682822da40730b890fc985a942f3e0b73062a4ef6610021e6106b087a0247b33c111ed44f7663e0a178496ecc7aec1b7617bb05ad8336c13b61f2704f38349c3dce2968936cc94a43d013ad98bc1826e255b30a7d06ae4cb663c8e0d4705a382d6c19b616db0f938279c1a4e16e714b44fd663ee20be506a24dd66170616b893acc7e6c56913b599b2882f0a56b316f306f987fcc3de60bf304058352c1a361f9b0ff5878e456922e5986ae824f42f8526598b79837cc3fe61ef305f98202c1a361f9b0ff58ad2451c1285985858a4a43de61e8310884be662f3a1edb19f48276c14060c030553820f27b3317891e6485ca41261259985bc8e6663d3216b894ccc7e4c2ca60b830b5c87b0c3d3226998b218357275330cb30ba24aa662f06088d0be148a66180217890bce8214c163208990f368fb243f921fbb043d859ec16b61f5b04ed87aec140e0e27055d87f9c13121f8506ce834243f4621889f0cc20042de63ee90b9087a0274331e99051c4a86612ca0c54990cc7e4c18460e2305a24b0663de20b489a0cc79642f0924198bc48356c11b60b5b066d87aec18f632a106c48efa611521fc895f4cd2241b3933e986ad8236c5b620b5b066d8239c17ce348919504c7a6120a0d050f674fba617960e2b1b74c2c141a8926e98f4c8b30275d31fc9068e8b82265d31ef30bb548ba63f2616f306f987bcc17e6172b068d82e2c3f36339115a48c9a26ed31ff30f4049da6120a086e9db4c24142f5d2b69848282aba66d32c69040048da613d62da90f79826c455e1256986098c44272d317390b3c4a5a62f3a0a6d05ce836746912366986018280c10793a698f36879c41b113269862a87b0c12ca28909634c5bcc67e21e809234c362c17161ef305f98352c1be62fa98b1c8dea610021f591ce08aea61aba26f10f4048ea61826083c9ed4c2ff473912da985c4827ac17d61ef305f982a2c171623289f54c2ff43ffa36a9840587fac1ab93aa98fc9827ac17d61ef305f98346c3f36398115b88dc82515339c10f1c882a62d321e809f94c7b542d0e0d8705ad85b6c76120b3b049848ca616923391047887c226a53163d0be1494a614a20b489c94c2d0c115d2929858585c2c3de6080b05cd8226c5391262984c68317a745309d31514c2fb47f91322998688352a445316910f544f0a62f3a08530ff18304c13a6083d05f38336c194d3fc9844e826725f93085306ad8236c16b60cdb040b82f9c78e13dc984b887e443d5135c98bc6824b24b933b710f234e7263ffa0d5c94e4cad242f8531c9866d82f9a439309e704e94fb262ce20d891e648c70413753ac985ad85e1a559309cb05cd8b0042ca53cc9860085e74163208990bc24e326157a09209464c5e2410a61fc90b3485c74106209d304f68214256931f9304b98f30246930b9b0fcd87bcc17e60d4b1a8885a643c71)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b05f58be442f8522fd91808878413112cfd8b218250c71f924fd8fd482d2271fb2b7d0b294a3f615361e9b107ec7bcc17e609eb05cd85c6c54f93b7d8b2182f0a56fb0b9b0fcd87bcc17e60d1b05f58a3824afb17890bce8330c2e3a16691f7282ce45ac9367d861282a4a4cfb0d5d052182f0a54fb0bc3193ec7e4c128616430b298d6041ab9247d866c8357270fb179d17de8214a60fb1789047389ef44ec12fbd84918348c132527bd8bc482b9c3dce0cdb04ed8349c2f760d9d053482622737b0c010bc485e7410a63b61066d822ec1b7608fb06b382b9c580a098906c4837c414d20bf10434835c41b3a0a2107138249c16b61f5b067d82fec13ce09fb04e9831e42e723e3d149ec264c17260cbd0f314f8f610a60be30bd982f642ff13a3d9c628594a547b0d1304c94c8f62f121efb04fd82d6c3eb61fbb04dd87a1c3f92203d9efc826227fbb3c8106c44bf762f121729055483624173a29a106dd48f762f12179d06ee82f741bfe0af30f3688c0419b608db06dd826241b122b45186e878ec16760b5b0b6d87eec164e2df90fe44a37610d21fc8986ec5e242e523b949faec214c6baa2fa116ce49d7616b61e3b15a24ad762eea1fec99aec30042f020a0f067285d941ae237089caec5e246e1209890f948ad145cbb0853059d8e9842db617331af04c9762f063a650be182cf444220d1a922eced541785385d8fc98208c18460bff064982dcc4161379d85b9891142f853b9d840082e241b7216b905f0834e25b3b34650f6a8fca41b0e08d10b6d89e52433b0e2717008eb525d3b1f5b0bad4da761802179d04298fc0440922735066d8236c1b760c0704838211c2c8e0d4706538369c1ace1f6705738bab4483a1f39190e8794c66ea0ae50bc08337413ba098f0f6a82854171e370d13768e634161d321d84298274c162a1ed50bb289432483b0c010bc485e7410a63ced1df68274c162a252d0f6a4efb62f3a08530f29823943f461ed50bc9828544dda0b9d05f6899b459421f050b5e87e124ddb0b271d6a85b6c4cda0b3b1ecc4f3b62f1208531cd68794c56da266d05f682e74164e16db059d824c42e52370895b6c5e7410a63ad505ce8367469121733049987b5413260a150bbe8344c145a09889336c30042f12179d0b8c87c642f020cdd04ee8263c4f5a34650f6a87f24142a1fbb1c908dc324f5b08530661829542e660b9d071382d6c17f60c671e244e6b62f12085304e982c54595a1ed49756c5e2410a63e4d14168274c162a1ed511968b2b66e5a0927059387d6c2db61f07059d87b94195209309b96c5e24173a0d9d0b5485c745de9232d860085e242f3a08531296cf6243eca1fc91d3087eec10f60b5b0fad82f1c1c4e17fb05ce8367418e61fed1cb285c643e3209f89416c30041ba63b4d1ce68eb54173a24d505f687eec16b617db0f1d824c410a21fc11b844e7361802179d058c82264111e168f06a78233c141e16cf060282dcc1006088d0bc18b8d42f861693068d82c8c3de634550587823943f093b4d8bc4827b4173a0e27059382d6c2db61fbb059d838c412620cd113c84f9361802179d04298b1d466ea0ae5058c87c64113237750fc2838cc12662e61043c4c1361802179d0661879543ee6280106f38d754671b1f5b0b8c87c6413ba17fb05338f122731b0c010bc485e7410a62049139a8a034681a250d0f298cdd415ca0b190f8c85e0419ba09dd04c78d1943daa0a1518da8dc3610a60b9d06ce827b4126608b504c98e124105a0d129286c30042f3a085304e982c543daa0ce51d30824c464ca0bb90b8c833746a6a2c0d8f318264a681b0a0f0be78eb5452d1280d8bc48214c6eea0bcf071785cbc1a5e0a0f0be782dcc2d463ad505ce836746dea09d3058a85c743daa16a9177acd0d43f9136f586008935413da0bed0fdd82d6c111a17db0f1d824c410a20c2106ba827f42d260a05171a4ddd658ea0ae519ba895d4131d33759d6a8c994173a1e3b1340893524aeb0c010bce8330c2f020cdd04ee8598c1c060d75045a827b44fc20b9d14e08305a58eb179d04298330c13a632b5058a87b5419ca3a610718824c464ca28f9046885e4419ba09dd04c7822d41c061fb50b3a4c6d61c4e092705ad87d6c3f7609fb0fe4836443f7132b58bc48214c13a60b15068e87b541b3a0ce507138e98416b60e310fdd8ab124e6b09e70ff382d6c13b61e3b0713859ec6a013535842982c542f661fb304fc8367472420bfa971ac2a6c3d361ef305f9827ac2e3622358be182f0c3d0626989a1ac7eec3dca0b5b0b834a0d67e020cdb046d8eb54173a24d50fdd87f3c16b61e3b15f248f562ffa0dfd06ae4b756602a173e9aeac279c17ce1fe705ad8336c13b61e3b046d859ec518926d58fad8305a75ab0e27059382d6c2db61fbb059d8a31269ab20110ba2493562f12085305f685ccc68ca1fc89faac5b9463c92f558f7982e6c4eab09430b294ed563f2631550b2982e6c3f361ef305f982a6c17d63c4505494c5563f260a430659835747b2a0a92932ac23b414653a558fc98272c1736165306a18205419f134558fc9827ac17363914942ac200417120b310f9887a125f2b16931a6287a124f2b0b3b07184ee561152394504984ce5654121f9291cacab243f253d959408827aa5b2b0b890fc987ffc3d4a0c490f24833a440713e958593836725d2b3965049d8cf843eb60ded05c88f092452b0d9d05ce8b256163a3ae89a4ac7e4c13d60b9b1ef24a25610023f1505c448256111a0bc29f8ac2cc43e6216849b8ac7e4c1a961f4b0f7985fcc13d60b9b04cd8e4526a2b1eed069a87bd2722b2de50b294a4563f920d9d108ace4843f753e158fc98352c3e961ef30bf982e6c133616931bf282a4a582b0a05051c4d0563f260bd30b918f1143d8530158bd687f7a402b085304f38385c7b4937e584518b0924fcb3f39058e8b6c257cb230111188c99247cb0b3b19324f79661220d5c96f2c5a4c15260aa306b18357253cb08e306ae4c79617da1f3290f2c5d8c15253ee584298261c17ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1d05d9499ae1b4626549d35c30041b1209891e198e6cc77560ba106fc491ae2f1209bb06dd87d6c19b609fb0693829e41552099c9dd5c30043f420d0899d5c2f0c17663149068d4b6ae2f120d8905c28264c11ce0b5b10d5c356c3f763e450fe44daae180228ab0bc44eaae10a61fff04b18ac4c4ea639cb0b6987dfc4ee635ca9455c5fc410121fc90fdd831ec16b60cdb0f5d8236c74d21f409195c5e2413121ebb05ad87eec198e1ec70fe485e34163a0b2c9715c2d6c3eb60e2706138ff2254570c010bc485a1c3d0e098705ad87d6c19b60d5b0fdd8259c1b760ae706c482624132625b30fa0837c43f9216710f314d72e47ba098d0f1f4e72e5d16318b1f654c72e1b12314b04c44fb2e3ffe2acb053f82bcc4ee60b7e9565c7ffc6996164f057989dcc2d9d34cb93c58852c15e6280104f382f9c3fce0b5b066d8276c3d7608db0b3d8362413123c3313b98b8cc18fd394b9f22859c43f91314b9bc585e2242971fff18798214c3ffe0b13047985dcc13a609e705f387f9c16b60cdb04ed87aec11b6167b06c48c4cc1311378b9f198dc024f171fff1ec58d82c15e6238b8b3682cfa7b173a830fb18a62c4b17166d0436820fa53171fff11054c62e3ffe0cff05798bc2a5d17179d0fc98214c3ffe310b0fee8334c19fe290b10458357413d61ef3068d8d84a4117370b1c3e8bc2e4ee617fe9b85c239c3dce0b5b04ed8356c3f7617bb06c482624786609e3043f4a42e2cda0d3e9885cc02c3ffe2c0b1d058d82e15fe096d051f4e82e3ffe3a830fb18882e1b7e0c6d051f4b02e2cda086d0f3682cfc79e6083e9805c5e2410a61fff1cf9835b416da0c4f053f826741a4e0cdb13b982dfc44a60c3e9cf9c7e4c3ffe24f30b2789dcc74a6165306e98263c7b6609e312c987e3a79e70d251dd14b3ce131237f106e2493ce3ffe397310798c3ce4ee60afe9079cedcc6ee53f7384298794c545137739ed989dce184a37a29db9c7e4c2dc609e304718594c167e0c7f06e98964a72e70b1317998d9ca62e70cdb06c48262418f63c329b39ceecc64e60d8911d989aca64e72c731ed9489ce19b608db15a24b1ce10fa09e31a5989acc6b66083e9839c214c130e0d2705f387b547742099c9dd9c31ec19b63fc311d9c21f47b672e3315494b6ce1b1235b39e19826224b671e710f314e6ce180217890fe48342414e20abb174e87d024d67179d0f5d85eec16b609db0f9387b9c4f8534b38bce8356c3db60b5b04ed8239c154e27c29799c7ffc44a63953066d831ec130e1fc705138349c6ba60d8904c4890cc62673c331719836fa7c670bf11ac94b8ce3f263a5304f18594c1aba0d831d04827aa78670c010bc4820247b252433860085e2410a6355305468874c3e820df1040487f2457a708a90f94826743daa2dd38539822726ba717bb1a698276c18061ee705c94874e2f12085306c48262414e21fc90634829a43daa099d1669c5ccc3fd934d38bce87aec2f760b5b04ed87c9c3dce083d050182e4a4ea70b9b0fcd87bcc17e60d1b05f58f114178535538bc48b764414539538bce8356c3db60b5b04ed8239c154e366905c94e94e3dc616e315494c94e131a3f009129c2b9c7f860c0305c94d14e1bca0af89229c30042f1209e705f387f9c16b60cdb04ed87aec11b6167b06c4826247b271f410bf88d64e14e21fc892c9c5e2410a6098d1b8489cd445fa30dd04e985fc41a3a29149549c7e4c1aba371304f5832cc6cc9349385c48599454020da30b2282f943d0a1fb105a44dc4e1aba0de31f58837aa56271f930be282354194a1f2519098357413d60beb0f7982fcc1a361f9b1b09c5f0c17860cb31b614a84e51060d449909c20043f2608530fff831f43cfa0bc3068d85c6c3de60bf30b798232c13960b9b0ba58238c2d9e1e3705bf837fc2ffe0aff06f785b8c13c60a390b1c8594c18fe0999054c8374c10da1e81049c82cfc1642098d139a823e413a60a6f068e886741b392763840082e243ffe0b310b9887cc411620b3705bb87ddc15ee0df707008292418ee166d123185f14194a1ff713d18238c4e8620b105494918e67460af30ffb830947f452063947e82a4a7f4728fd05498de8e11c627a391a187e4a77471f6305b18920a67473dc305e18346c3de60e2b05d5825ac3dd609eb05cd8357410fa3723155149a8e131a0cdb11804aa8e19b228c29951c2ad43f9922a386008cb645bb20a7504c4836241c4230a3840487d0241470d891950822a476c137238fc987ffc12c6167d04c68888c5c461653048e8374c2e1a0c5107188dc2461ba3a609711c7d8c179a1ff7040e8ff0c53420d9c9111c214c11660d630ffb8ff0c19b60be719508b82476c13fc38bce8329c15ce27c3841e82e4c197a099299e1c20f416b61f269ee1ca70c2f860d1b0f79827ac4d3129c384a18db0c3f360bf305f589a626d8729710fc949b0e10c21f409d61c357413d60beb0f7982fcc1a361f9b1261c8c0c2f8538c3866c835f251870cc5064a87d1241871f2d04c487b1c6e870b5b0f5d49d0e3f2617c516928b50c4687248306298c00a5a871f9314018bd9417060bd30b4985a6c3d3609f305f98252c1856171b0f4282f0c18b20a7d051c4d10e50862483147e8879250871f9d14018360c2f86171b05f987a6c11c60a9295c1c58f4670728fd0b4948e0e2f860d1b0b8d87bcc17e60bab0f4d834943f2624830549832cc15660b0c9d41c357413d61ef3068d82f0c1a4a3f651daa4920e43fa33fc9c41c7e6c2ca5288385f282d2261070ca30f9e4820e2de60df30f7982fcc1a3627590be14ac0e3f361feb193e48c0e17861f931681c360c4ea935038b798a40c1be53903934c8270a52071ef305f98346c3f362a029701c357417d6260385f987e6c4ea92a0395a482f0a64070b210f404880e17120be506f282d241a720c9104dc4a00e41a2245c9801c357476aa366504f54bff617121fff069487bb277fb0b8906d485d4267fb1f930b298fd943de609eb1a4a835742d2634111ac0487f617361f9b0f7982fcc1a36) (ReplayFast.packedGroup 6 0x2db7127b8f0843e662fc9040b8305c142e0b5b0fad8336c3f760b6704dd8dc0459ef09891e198344a49ef0c01047387b9c16b609db06ad82d9c2f761f4104c4820243fe20d1291bbc89dc52ed3d77860182e4c3dfa08e705ad85a9a52ef179d04298274c6d6e09e705f382d7416b60cdb0f338d01244ef0c010bce8214c10e62db705ae8c26c19b60d3b0fe88fa5c13120ba10fa08356c16b61e6704738b0325b6f0c011fe189acc69660cdb04c487d041a762eb785d087f426d6f0c0104298274c13ce0de705f382d6c3eb60cdb0f5d85d9c11b63701121b8ff0a7e6f179d04298b4dc18062837043982bf413a625c904ba4b4de1802179d0429820f41406283704398274c13ce0de705f382d6c3eb60cdb0f5d85d9c11b63701121bc262461460d12941bc30046ba60b931ca9826242dce1f41043085b6c168e097491ebc36d41806097506a38336c1a76093094ebc5e7410a61fff06c487aec13760bbb0bdd82d6c3eb616db04ed8201c110e1f2704f3825ec1c0e0b470f738955c3e1a0a3f1ae9821cc13a63797041e82bf42efa097492abc214c3ffe369706778fa5c13a60dd30fff8f15c74af0a3f152bc5e746ba6379711d44f15e10a61f1504bc8815c1266099304b18ecea40af1ea904888ae5a5f2f0c21045a4de5e2f460a030bc94ee5e15fa1e7495cbc7ffc1b220a2f063282a642f06296506dc834e4566216ca90cbceaac76753e97842987ffc452d3697842987ffc592e1fa304e988a5e10e635d3051f4b25e108a3e490f824925e670e0d890f5d826ec1b760b5b0fad8336c19f6080704f3825ec13f60e070fd38305c1a7609870f6a827946c2e0d2513134b85e638e0df49b0bc2004682e0a19070c85c3c3c9e174f1e5282b3a682f1fff13138959c2efe08ff0fbb87c7c16be0a0504468214c3ffe30c706778f39c13a60dd3141d8e2c465ce20e7049982ebc3e7e0c45065187a0c193233949973c7aa412223d269e73c7ffc11660b15124182ebc11c616d91c9c4839e10a60b15050a8274c3e0a093304224ad9e2f3a08530661829e43f720b331c7c4959e69b61f0d05028200454ce0dd50bea82fbc3ebe16df14134a99e68ce385d054185e0c438e0d2e9a33cb29c17121f930b5283694193e29a70f548c1cc5c6a169305918f31c3e66166f0622832642f72296506e74a69e10a60bed06f68274c162a2e350b9c85a4c152608e319138c9741b9d2ca792538c94c2c7d24a784298dc9c17da09d304598920c3f3a3cfa9b93c7aa460e6091106e98a0ec71623d278fff87a0c2f860b1b04f98a3f4135616eb0b4982fd419461eec9313c7ffc15fe241b1a6d4c89e2f12179d066182fb415522ec71c7c87ee2504f085311e382fb413a60a5f04598de7415061783176382f3a478f1ea904888e71c2f060d9105e74e71e2f8609f518e3caac4163521c79763836443d512ec78bc48214c17da0aa904e9829e4162a17389e63c5a8c1c3d2cc78fc9827ac17361e5b18e883572618f08530fff85dfc11fe1f770f8f82d7c5c8e0805060282ebc145e0b1506c887f4413a61ea90b7c82ccc14f12e4793c382a6c3d361ef305f9827ac2e3617c305e187a0c10a61fff141d8b3041ba62fa105d74be1e11460aa3141d49e1e2d260a9305518eaaa670f1fff0b58859c45e0e177f047f8293c3e3e0b5f057f833bc3e7e0e250b5185a4c3d360bf30b8d82234510d2c878b328cb4419ea08f505a64a21e410e0a0518c04821e140a3f079c628a0ea5e0f080116bd887ec73f60e251bfd8841c4df60dd50fea8297c2d4616931c0882532420f1f9304118288c1c460abf0b4985a6c3d3609f305f9830ac2cd6171b0f42825343c9a09950fba82bd42f8537fb8fc98340c160608bf0b5185a4c3d360bf30b8d899ec2d8539fb8f7782bbc12de26fa90fdc200414320d1917e28363a4df7088d0612883ec69f60a051e7dc9d8c755620629a7dc281451f60aa319c14a3ee2ede0ca319c1483ee17121f930b52826941c3e166f0b518be5266f71fdf041f8e91463012d7b8ffb85e7c17fe09ff0567878dc17be0def0f5f8e9ec4cf71f0d186e4e9ee140a2c7a953dc7cf41b0a0a1b0bf9828aa58f7080105c48a2ec17461e830b1a88aec410617c3068d82c6c3de609f306c582eac10d6166b060d82d24169a094d0f9e823b4171a1ecd04e6821647076170d04a887a0245771e831d9d85f0c2cca273b13354e2ee13e6165a945dceaac7676166506c1899ac2f86273b9f408596a76770b890fc98e0ec17860d1b0f798362c17361e5b05a48bdac2ca5213b8fc98261c1a4e30730f6a826741ba609e5040e8e0ec58770bc319d5886c41a35383b967e87e4a5077280313d14c0ee10a63eeb148d8c06c1266099293edc342413113bdb8bc48214c133a16a9045482fb43daa246b0f318274c3cb209151eec4fb6e18021ff10fd0837e43e293adb86008356c19761f410ff88e9ac3e2934db842987aec1b763f8105ad8336c14e609e710524dd6e180217890bce8214c1b1209890538859c411521f4105ce8ca843fe20e27066d82d6c2d760d6705738ff0c3f760bfb044382e4c45d60b7d1d358794c3e29305b8bc48261c170e0cdb04ed836ec2e4e3fdc95cdc300443363b61066d822ec1b763f1b06c48b6ac13020d7090cdc5e243e5216a9187c4da6e2f12309b066d8c1cc11520d8904dd85eec3eb609db04b387b9c5819309b86b382b9c58193f1b860085e7410a608db06dd8359c15ce3fc30fa08362413260b5d0699896ca52371789190d8336c1b7609890634829a43daa3bf904ce4c86e2f120987069387b543cd2099c920dc2634167d381b8b6d82cec3fa1301b8bc48ae8453d60cdb06dd8262418d21ed50f4382e1c3eb609db0be385c9c3fda099c94f5c214c130e0be71d724fbae2f120ae70f738336c13b609870bdd880f245d7179d12758264c16ba1e629275c5e247f8626b3066d836241152307297b5c30546cd5376b8bc48239c15ce1ee705ad8336c13b60d5b0fdd8209c1a4e17bb06c48262411522e6b9e198ff226cd7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178906c4826242e52319f1d9d87c3447ad6ca1860085e242f3a4f212f90820f43e4e0aa705ad8276c3c761ebb0f6d902861b12394f04c457c862f462baf04c953c861802179d0fff8239c19ce16e7127b82d6c3eb616db13598d2cc3e4e0c1705a3826243e82083d1588821842f461f33045e879d4147d49218bc48214c3ca676210f738276c2f760d890b948ce3aec436bc1060085e7410a61fff2be08362413121671051f9208414060b930bc9821cc3fc60bbd0f6a8c67c130e0861066d8351c3ce948218bce8214c107a1f2705ad85a1c3cce1ed50f31821cc132557c18429836ec4d660cdb043989982d7831fff05f189a3c172553c1860085e2411520d890f5d836ec2f760b5b066d8276c1ab60cc70f6387c9c16ce09e704c387b9c3e821ed527608fa5cae814ec18bce8214c3ffe080939608274c403e083d1bcb828fae583179d0429821cc14e626b305c987df43e594cc18538836243d7609bb06dd85eec16b61f5b066d8276c3e4e09e706ed825ec182e09870f739cd043da95741842987ffc13a6093304c98ecfc74ae0d12b9a0c5e242f3a08531f4b8274cf282083d0bd18a7fc2f260aa90b5e8e322f28308531d9f824cc4451494186008214cec025c4104c0829c41b121ebb04dd836ec16b61f5b066d830ec13ce097b069d8261c3daa37ff04e99f10617da2228ae20c214c50de65810f298eabc17c62a2b1b4d87b542ce20b150539836243d7609bb06dd85eec16b61f5b066d8276c19f6080704f385dec13f60e070fd38259c1a4e30730f7385ce4592e0ded19138bf8477b56581a48082fb4e30179818bce82624523e33c30f5d5c6066ade0853148f8ddac767e0b23071987e8cad01768184c6831daad03098d3780830042f127f010fa0968042e520d9106c487aec13760dbb05ad87d6c19b60cfb04038209c13ce177b07038259c130e0d27059c8227477b57f0186ad8b8ac2eb56f01860085e242e9a0809041287d041ab60b5b0f5d82dec3df60d8904ac85ac42e521e790fff82dbc1b5a17cf0fb582a6418ca09f30615836129203085304e98a5dc17ce2a5f066d8dc02bc032497136782814f8017601982d89cbc3daa0a711a6d83622b4030c010ff88202417422a5f11cf82fb452ed7c018600887fc13020a7106c487aec13760dbb05ad87d6c19b60c3b04f3825ec1a7609870f6a8b7fc6fff178904298794c162a307305548f7fe15a21fd096ffc214c13a60bed1d8487aa253ff17a31e1087cca43ff1789042989cbc3e1a286f173f8794c755e0be315158da6c3daa1671048a82c541b121ebb04dd836ec16b61f5b066d833ec100e177b04fd8381c3f4e30730b9c87c1415520ded15b38d0625cff356f043e8a47c16e2227f0ba78dfba44ff36b11a3f82634127d347f84298defc6e020c09066d8289c1a4e0be71d144defe54be297706e988efc131a163e91dfc200417123cbf05408252418ee0c031bb582e4c70762b7d04b18204c470209770bf288afe183a33aa9e5fcd2fc131a0c1e9a5fc30047a7e2f3f0409820243e823953042f4bcfe6e3e0d890b588ba7a767f28a10bce4acfe3e82099d1c908356a7a7f0825060085e2410a635df069087d04633e0d5b040982d6c52ee39530f5d82dec3df608e706c482564132616b10b9482c8c1c661e790fef82dbc2f9e0a99063285e0c76763aab0b1a8a9ea6bbf0c01156f8204c10121f4106ad8e54c16b608e705b78d47c79bd2adf86008c67c1742379e9e6fc20041802178904298204c10120b9304c98da6c3e820c0307198356c16de0b5b108787aec16f61efb0f408362412b217290f3c85f3c70760891063285e0c66e12a5f8429859c41b121ebb04dd82d6c3eb6080704f38381c3e0a09d30fd1821126f3f17891b8f836241152172911cfc7f443c760b3b05ad85b6c104e0b271fe44c67e18021f411f98834225d3f080106ea82f543faa0a5f0b2f8217c1806376b05c985e4c12c60b230fe68253412d61ef305354dc7e10a61ebb06dd82d6c19b6082704f38349c7451351f84008366413323a80948fc300410a609890f5d836ec16b60cdb06ad8331c3d8e082704f38349c3e8209d305f682674113a201f8bc68204c176a172c9bf7c20043f260853050c838641a321717069b85c3c3c9e276f05b8826243d760dbb05ad8336c13ce098704e987b541ba609e50412828e41a96174b0f7982fcc1c560b9b0b8d8ed641689276f85c48209414720d4b0f798362c1c562a129ab7c5e74107a36b70f938229c194e0aa705f682d6c3eb60cdb04ed87aec1c4e0c27063d87b6c1b122e6b04c44a1be2f3a0b5d1d578dadc2f460bed15d78ddac13252baf927b8f0843e662fc9040b8305c142e0b5b0fad8336c3f760b6704dd8c72c59ee0d889d57c5e2410a61e531275821cc3f661ed504c382e1c19b609db06dd85c9c1b1208a904ce49cbe180217890bce8214c5fba305b1b7c87b543e8234db06c4826242ce208a905d087fc4101232a105ce8336c1c4e09270fbd8329c1ace1f6705ad87d6c19f60bfb0443827ec479e0b5d1fe1821cc1a2523cf8bce8214c107a2ca104ac8d0141c661e790f2982ce47db608fd1bad49b3e180217890fff85dfc11fe1ed70fbb8293c3e3e0b5f05028a53c3daa168704c38361c16b60cdb0b6d8356c1b760b3b06c48262414e2394f8b948e13a529f0c010bc48a75c14e21671045485ca4509e2a4f8f9382a9c16b609db0f1d87aec3db63e8e9c27cc43c3e81284f8bce8214c46ee1e5311fb82d74751e338f15c7cda3c1725338f86008239c15ce1ee705ad8336c13b60d5b069d85eec7d1f1f4112f087f426d1f1fff1347c300c147d3a8f860085e7418260813057e85bf411fa270f0fa08356c2eb60b5b0fad87aec157627da9387cf83c19b60d3b054387c54621e09890f5d82d6c17b6290f846882982621f2eb706004843e57ee1f929f07c300410a60dbb0fbd8b28413120e3305d0825643fa21e3b049d82d6c3eb61fbb067d82fec110e09fb1d6d879e416712bf786f98980c6a0523f78bce820f42f46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2786b3c4c33dc3fee0ab707128d10ad713293d0bce52e26bc0260e135b89ddc4bb127d8998fc82cfabb135f71307892024c31278890bc78597c1a3e1fbf38c490224cd117189840283014bc1161898bcf82ffc159e0bdf204499a24100a0c05270459a262f127c890454836243d760dbb05ad8336c13ce09872c845f226131a305b05ce87b541c4e09e505ad8279c9411788986568363c1c3e0a5f055f90424ee1240898f868c16c3daa34db186e83622ee1317893c8494c2411520d8906dd8336c130e78510f6a54c2660e60cdb06dd836242ce2176f0fe28338c9212650984518a3f41125790986e992422b2131ed504f29282292131f931d9d87d8c16c638fca084c2014180a7a08af04c26bcac12082ea704c29bc2e5e560984c68fd7448323374bd04c7abc131a28351fae52826180217893c288362413120a710b38822a42e525f71307894bc4633e0d2105d09802490131e370bab832b411ad6009b3f8831fcdfe20dd32c785bfc63f263b3b0f718278c71f967f184299fbc4162a09d306e99f7c419c63b3aa9f8c25d414ea0abd045a5f7c62e7e1f6f0b518309489221f9d0400858d43d0626590be187a041636085904f98306c61057ef1ba7885cfc135e1f6f0b5183094476258f106e9878d489221e83042c8ce52a5e308531b808245419b609d305138349c7ee574f186008c67c17420ce32db8963c610a609d305398267470360b26b078c27fc177e0cad045f57dc63fee16770656825daeee31fff057f99dc61b7e4771865687cfaf6e32811044956dc61ba63b3ab5b8c7ffcc0c273d13b5882024ff621ed504f2905c42efe08ff0f6b87ddc149e1f1f05af82bfca2e257b1051f545c6140a088d2138505c6d4e20a7106c4826ec3eb6097b35d88214cc7627c4104398274ad4e3085338f09b94413a60bed39a8509c614e20d890f5d836ec16b60cdb061d834ecf0620853058a8274c1ba61f931d9d85d8c11c638fcbfd8c261cc3c20cdb27d8c29c41b760d88abd8c214ce3c27f5104e997744dca16bb184c68af1297631f930b2988ac45cc963b1b4d882c54e3c20a7106c487aec1b760b5b066d830ec1a767830acd8c228c146569b1842987ffc13a66e5105388362413761f5b04bd9f104147d76b18429826243d7609bb06dd82d6c3eb60cdb06ad82f6c110e0cc70f638209c16ce097b04b38305c130e0d270f6a82794846234db0f8693cc4de6209d3372882fb4a6616f31b9708214a9e63085304b1821cc13a60dd305f682674103a082d319894cc614e22228b198c30043e8247510fc98307c2c7e093f2318859c4826216630f9982a0c140a66310be18bd541a3541318bce82d7412260a150b578201416866631961d87e4a8c63179d0f54988c416ba09130f628374414c16231b0e885e7284631fff0bbf823fc3dae1f77052787c7c16be5831051f5e0c62d223dfeac18d40c410a672e10f8e94b82a06308530fff8258c10e609d306e985e3497a21eb504898223476760a15040282eba97a31f1d06965cf4613ce245305ad82024fba31ebb04c45774618026ed104c487aec16b60d5b066387b1c104e1f4104da87c742f1a0d2cb0e8c20f41c2616fd148787c52dda30c010bc485e743ffe08090604838b43e820d5b0bad8309416b61f5b0f9f87aec2f0e1e470f3385d9c1b1209130b58859c411520b5d0bbe833bc3cea16a32b88822d2fea30c01040b8305c16b61f5b06ad826ec6101475185f69cd44131209bb136a90d42e6a30c010404828b4567d4351860085e743d7609bb05dd8d36c16b61f5b0b6d82a341ab61f8705a387d04136a7411041e822d42efa1e74b728c300410a6659104c487aec13760dbb05ad87d6c19b60d5b067d82fec100e088706338279c1c0e0c17069d87d04b0a209d2bc28c263469b558518fff95644147e0c0105f697e4498c27f918bd087f42bf230c010bc485e741986172906c882ce498c20bb50bd083184107a1f4306fc87c5459e61705063187ccc1b7a0c44aac8c26d498c16591860085e2410a61fff040487d0448a60d5b046d8274c16b60cdb06e9878ec3d760e270f338205c1b121671045485ca49c22177f047f87b5c3eee0a4f0f8f82d7c15fe1f3f2788833ba89231f933f088224c15361e9b0f7982fcc17364de10b8d8594c3d660bc2a788c2814ca2177118f5a820f2ae23179d0fff828d45622083d0b31821f45f9227e10541828bc15320c65153d836141aba3c11041559446f22245118f86824c2f22341110f41836642c6a17c318418bac4163541119d9d9f8463f26176313a98594a9c23099d1950820743e1a098d2c085e8463f26082306118224a9423176304495c84610021f9305ea85f5417de1f5f0b6f89d541c1974118bce8ac443cea0cbd045e8fd52b023163f060f824fc10be1e8f050287e4ce7c216631faa82a0c2f860d1b0f7982e6c2ca64be1059f5af862c6a3082a5f0c5d8c427573e1861e87e4c9bc21ef3068d82f0c2c862e02a6f0c7e4c13d60b9b0f2d835742ca60a4305d98b31c74a571e18429821ccbdc161e1860085a1c69020986af70c214cc5c209890f5d836ec16b60cdb066387b1c130e1ed53970c29cca5c3178d059658b8618021789040487d041ab6175b05ad87d6c3c761ebb0b43828ec1b121ed50b9482c547bfd60e1860085e7410a61fff0589925042efe08ff0f6b87ddc149e1f1f05af82814998253c123d098184e4c256610f2985f8c17260993065e820f454561f7d0f6a829cc82c21f4104048830a82c3175b056d87d6c2db609c70b638d722acc3179d24809a18417260993065e8ae3c1079726186008239c3dce0b5b04ed8356c2f763080a630c30041ab60cc70f6387d042f1a08090b965a1862f3a0813127b97c84107960618f938329c154e0b5b066d8276c3d760c7b0f6d8b6ca8f430c010bc485e749242490106e99b28416ba59a1047382b9c3dce0b5b066d8276c1ab60d3b0bdd90282b343179d0fff828fc18060b9304b18304c15fa4aa104dd82eec3eb616db0fc382d1c3cea09750b46822d29543) (ReplayFast.packedGroup 6 0x164b04558b652fef352390f6a57de6127e4f78b7bcc2b043d014f79869287a3c140a5b78b3bcc2d8c696147798b9087c8411895b79860f965e4fb12085f3abc820fac6f33ba3103150de63d1a3b61117e8dc2467c22272babcc7f7c2c7e3a4519bd8fc1af2f30d83141d565e6e7a24e791db089f9419b60dbb06c48262478666e7993ae87eea9cf30c010bc497ee416b61ebb05e38389c1b1209890bf8820243f920c7b066d8236c3e821e71042f858fc16de1fdf0b518a3f411261763047187a343f26733906e98e3f2bf7317890fdd835ec3f920c010bce85fc4163a0989119587aec16b60c47066387b1c16ce178d069682bf4cb7217a10bda596e612d23dc1311c5e6e62f12098d19298dc2445fa0cdb046d836ec568a395d0f1d890144ec176b984bb97dc477460a92a35cd02e461457ab984c68ed8419b608db0b5d836ec108e164706a383624f1720988a65cc2f0c49622cc6aa5cc32b4748964b98471827641af978b9b45c8cf84568968b9a05c922e61802179d0fa082184a7e140b98600826041c4235f9053a87ed42fe20c091e19884547ef15b398fff9852413594b39a5088594ae67308530ff68ff12c67338fd0fc950ce643561788be9cc5e2417e20a151698534e6180217890fe487eec10f60b5b0fad85cec15760d7104c083422c2730bc707139b0e2fc73080105ea87f542cbe0cad06718c61465e21fccbd1cc5e7c1a3e0e1f05b9832b441f5523996e98214ac4730e150489508e61a2a257d0f6a9b0e6133a4c3996698214ae8731f930b2982e6c56fa1ef3068d8edf2d07317890ba4820a49852097306b982dcc2d2a0b950bca87e5410aa70e936ec82cfcfbb20dbb066d8261c131a219b1a6d87b52fbb30d8904c68c372dbb348e9288c974642c7e5e592aac8217c3d1e093f05c485e242f3a1f9305b78307c1aae165305cd87e6c18b61ef305f98202c1a96082b06f982fac2f160b493c6c82c8cdf320d89053887ca43fbe286f05d195d62f1b317890bce91d64107e73d13fd89f2642d620a710f948361450de0d992bacc20f410fa0d5ca3acc2004143a435931ac87a041b820ac10f1c58d662de27558a1acc20041b0a09990f7887a04eab30951234c5556610020c810540827dc47020ab705cd87e6c3de60bf3041582faca8b15e598b38836243d7609bb06dd9be6416b61f5b066d830ec19f6080704f385dec1c0e1fa704b3834ec130e0d2731cc551662f12179d144a8a15416460b3d06ae821f4107a6f9906c4829c43e52286eb7ccc7aec13760dbb0bdd82d6c3eb60cdb04ed8279c182e0d270f7398662c7330c0104298330c3eca1fa3043187b5460e609d306f68327441ce37ff042185ce413023bdab0ccc5e7410a63b3f04c9820f4f7d23c212be08fd5413a5469985c487e4c2ca6179b062d827cc10160a4b0bc5893f2f933085306c487aec13760dbb0bdd82d6c3eb60cdb04ed8356c18761ec704bd8305c1a760d270f738e0943daa5b1905f68274ce58208091bff56c661802085304ce8c1cc14e629ff3e208c28cf3015d198bc48214c3e4e08a7303082d6c3eb61ebb0b438389c184e2bd306c454466151a7c190f938229c194e0aa705ad87d6c19b609db0f5d85a1c178e0e270613831ec3db60d89121982622f83355e90f5d826ec1b760bbb0bdd8d74c16b61f5b066d85b6c13b6082704f3825ec3f0e0987069382d1c3dce7be90f6a96ca414e253e8bdf4c5e2410a616a90b728c224133953e98bc48214c11521f2904ce8c1cc3f6668611fb9557a62f12179d06c48262414e208a90f948a1bc107a0c03337482d6c2f0e1e470473822d4772e0b92b374c300410a60d5b0fdd8209c78661f410fd082184e9d2099d044e831cc3f663d76ba74c249c1a4e1f5b066d87e1c1a8e08b50f3a523a643367600b874c3004171217890bce87ffc2efe08ff0f6b87ddc149e1f1f05af82bfc56920b9b0bcd87e6c18b61ef304f982fcc1016082b0525837cc2f160b492f14833bccd5216b10538822a43e52172938d487b54147e49a92234826243d7609bb0bdd8fa5c16b61f5b04ed8a5dc1ab60c170f738a7fc3e82083d0690821f4767e351f31d4511a610020c01042982dc4671e43a90f1d834ec16b60cdb06ad87eec16ce3701112987d047866087306908344c3d023b3f04cc98ea616460d84a1d4c300410a61fff0fe88314417421fa90fa08e54c143a08732b30836fa93532a4f06005c6a61802168704c38361c16b60cdb0b6d8356c1b760b3b1f4759aa63ffe0d890f5d826ec1b760bbb0bdd82d6c3eb60cdb0b6d8276c1ab61fbb044387c9c13ce0ddb04bd87e1c1a76098705a387b9c147e178904298d74c8a52168d2d9487b542dca0ca92f248274ab6530c010bce8214c14aa087304e98de5c107a3b3f057e8300c12661e7517cb87aa28a5317890429824c4518a0ca90b4887b547e6e0873152b87c52bc5316710fb2836243d7609bb06dd85eec16b61f5b066d8276c100e09e707038261c3dce36970f6a5b0a63f4609d2a614c5e2410a61fff25c4821943e5216a90fb2833942dca0ca906c487aec13760dbb05dd85eec16b61f5b066d85b6c13b60d5b0f938279c1bb60967069d8231c1a4e0b470f738274c116652492ce483014fe920a2eace4d144410a61fff3e64903243e3e6ec904ce87ecc6ba56ec98fff85c3c17de1f1f064f85e7c2cde382507128347c5c6a0e1f0b51832b42d257cc9842987ffc11fe0d2f0f778e094133a1fbf0fd98d74c2f060bff055f83894195a385ca064dbd24fe93098d10cd57d2651fa2786b7a4c7ffc2efe1f77052782d7c145e0cef0fff8a3f4bc920aff071289e1cfc92174d30a49d52413594d498b46824c2ea931f930bc185f0c1a360b1b0f79827cc1736165b13358594ac293176b107e823aafc931fff33b8579261802179d1ae982f8c107a0a030bc982ef42f7a09210f3a9fe443e815249b6248e094198609310bba83632d8931fff051f8214c4336099d0f8687eccd7127d8905028217c183e093f0f4799e24167e163f05b78b8d41c4a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x992afaad75541b116f55848287cba9eab17630f71831faaeab08cb0f658ee728eab080105c482cc42e621f3104588380414925395294a9fd92baab394b0bc45b556bee22762a6aac5c2c50b2080b05218226c178579559cc0892c474a96955850a9f4e43daa098910f08261a82ab0801129c87d64582a163911ca85a6416421760a32ac38746cd60b510b3e85c3294ab0a19070c828e2a4ab0c1d040082ad41afa170d065085d4298ab0d8b05c587bcc17e60d1b05f5899f2b0ab0a4306ae5a15610a60c0939e88efc4131209d30f5d836ec16b60cdb06bd8261c1a4e7e952cca826741c2a173305e887b52a72b080105c487e4c19020a810b9887cc4d32a16b3065982acc99723a52accacf3c4fd29699599628346c3de60e2b30cac5f942e8941958b518224afd2b17890429831ec1a4e0be70fe48b8241339469585ad8239af52b17891df88ca84163a0bed0fe454a563f3a0c3d0502928543fee0b730bce8214cdc2a551504b18338c12ee73d13030820f463020d1b0f79838ac1736238106e98274c1a3a5b15065b82d646b815b158ba182c54402a167305ad8245c3d761f5b06c4826242eb6087b1e19554563f2671151ac085f0c2ca6163d3db882e6ae22b0d1b0b8d87bcc17e634950f4d8224adc2b17630bf285d141c561ef3068d82a6c2f86163d0449528563f260b1328f29af94156e0d9932b287bcc1c560b9b2bf288e04c02a09850615827cc16360bc32df28ea62c02b1fff0b1e82e8c2f86171b05f9823ac175957e59ac085994163624c5367256f9699ca1f92b5f2dc79412c61f93287287bcc2cee0e2b05cd85d14112a17e50f418594c2f861ea3047682c6c71760a32b8f2d2b942f1151e58b4a82e5456920b9b0bcd87bcc13e6082b04959b394156e17450bc48258c95cb0c7711298d74c72a60cdb06c48f91470116ce5a07285a1299cb08950bf28594c6b0209a3058d893143d0968e584c185e6418ca3a64a872c346c630160e585029fd9281cb0b3d0f425fd969aca1e73056a82bcc500227630ffb9cf443f3a0d2504bb8920c77463b6505498d35415357d658bc49ae1410a56d65b41c90de29acb768104129b692aacb179524b25959610560d1b1a9482612b2cb1fc906f887d0292cb097305b985a54172a2b490ffb82e6c2f361f9b042d87bcc13e60bf30bf985b2c14d60d1b04958326c17d60acb3a32835741a8a1e7d0ba25d1963f3a0c3d0b3b858d43d06164d04a68270c3eda0b23059e82e8c16862ca1055b832dc773a0cdb045b85d14130e0a27069385d941c0a0de304ce87b546436174d291c5b6968b4a1676a6d2c36d43e8175a58bb18d252ab4b43050bc959696a18a7624a2d2d071410324aa505b98ad243fee179b0fcd8329413e60bf30495835ac17d60d5d043e96a94f50a0976ad52c5e24854a0852a552d1c942cc25c253c5293c92854b44a51fe18336c18f60d2705f38ca84592a0d9ca252c258c554578a5863b943145b6227e517cc8207412ee1ff70fb197714430217cca792c31dca18a2f992fe287fda8e4b5b253492831dab64b1755065287c944ec61ff7055b85a8c2d260a9b0b4d87bcc13e609eb0615859ac1aba2c870f425a496ec4a1ff72fe2977143de609cb05cd8590c90496e2594018a3f4482176258bc48b76465b25a4506c48262419b60c7b06938ca841b3a08a9053487f22b84b0ca50f9287fdc156e16a31f0a85a4c2c720a9b066c88842904b6fc53ee28c0e4120a73c51210832dabf8b088d13d15bf162c867dc5181c82414196e1f59057c9cf1450760a0d16635cf163f260c5305c1891143d857dc584468918abb8b1e4b06a582a6c2d260a930b51879f418fa2c15254283162938b1eb504da820f43e6a1f40a0e2c30f4c18a0977040c89f942c6a718525a287fdc858a1661063b85e74194a22a330309dc42858b0ca52742859ac13e60b4b0f1c83664156e0c7716ec943141b1209890b388daaaa18b5b45060058316c28a1fe90b1a83004e30a4b450ffb83294a68a0c7717cc96d1619c21ee10fa052d16194646850b4954d16194a4e850b35827cc16961e3906cc82adc18ee2dd9196c83624948a1671066d8c1f4194e4704b0a2c598410320c7729c287fdc908a163506529c614948a7a45866d96916194e0ae72382529161a4e32a106ce87db4103a164d0535859ac3de609f304b582c6c3d060bcd0f61830342f85484586a38cb6419b617551180501162f1208530f938329c16b60cdb0713831ec17ce32a106ce9ae161bda09ed10d087f22a70b0b7318c28338c1536169b0f79827cc12d6166b0be687f346de2080d1c585a6163d3209830f9e5c61616e62b490ffb82e6c194a1ef3053593a162c9a094d0fb682c8c6f4146859c088dbc2f50b0ab519518258c5c454a85868d889c2e50b430504ba54a16170609b8b142c33642fb20d5d05d183612d90b08d90f405321618022f992a42c2384c90b16e10fa05121610020af10f8482a2c3d161ef30bf985bcc13d61f4b0b1c8236419b22ba8bb82c7a0415b20d5cb382c26346d3947058bce90c1444a66b058bc9825d41aea0afd05de820f2860b36690bce5f4163f2609e30f71835742ca60d9905d1859941b097905854985a4c3ec63e08a482c200412c20b610f4058416421e0d8310415f81610021feb11b48202c12c20b611bb4598162f3a0853060987f8cd40b083d0bd18274ae40b0b89060f831dc1aae0b48be02c263440915c05840182f7ad80b1789183e8ed8419b608db045d836ec3ece0d8904c496be41802178904298ae6cbbf217f11f2282fc414d20d7106ce87f04124e1f5b0f839f7e43ca60d331d9f8344afbf339bd0f72577e62f1208530fe487eec10f60b5b0fad8389c184e0d9d051687ecc113951f9bd5c98be43e1a3b61066d8236c1b760d8904c492be42f12395d2d7cc7b54480a32e4a57cc5e2418d252f9b73c87f22c5f37cf9059f50be63eb20d7cbe7cc2dccbef15cf99df085c6ad9f317c305e18360c707554f98fc98346c16361ef304f982e6c2cb6165306c1966c2c1f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x905055c87a5c2fb21778a7b6dedb415aa28011b588d7549ad97b6d9b589b9b41aae5d6d0f1b8cb64b48a0cdb34b68c94abadb0d2534b6905b29adb1e9722b6955b61aba6ead04f5515b63eb21e431ac282f0ad2db09051b1c87a5ce0da795525d8505b6ad5a7c6d313689e8adcdb1f930be2901b41aba09eb05f587bcc17e60d1b0fcd9c9b62f862d0305e1589b6b8da28033e36c5ab42ead5c6d8fc98314c1b0639c70be182c6c13e60aab04d599f346f3a0d34b836c2594a50a0b831a12501b616120ca50f92878dc1b2e0cd9047187e4c3ffe4dad0f79832ac3d560aeb068d82a6c2f86089320ca82f4c6a294dad8645838ac1c360b9b328487e4c2ca628030bf28290c997208c50666972d2fd5b1f9d061e99ab2dd5b1ef3068d88102ed5b0ca53b1255ab6d0727ab8b356c2064855a08ad3156878dc16e60d2515c188e0ac55b0a6d06ab50ab62f3a1e831b589fcb42f860b1b04f987b2c135640ad1b1c8fc0419b60d470653914b4107940ad8f4c87ae2fe5b1e7305ca8ad24f65a0b9b1b1c87bcc2d9609b8bd96c5e747e020cdb06a38329c107a4d2d05b9878dcba5b0ca528168355a9a5b17c3058d827cc1356452d86ab8d7e4146a09f4b496c2094a259492d866d8236ccd99512da1168ad241736179b0fcd87bcc13e60bf306a587aac2f560beb0b1c878e4c45a6ecd06ae548b614da502cb116c24f4f399422da1e69e0b41a96174b0f7982fcc13d6171b1dbe83572f05b1639066c8eb0ad05b27a3053e879f446c9502da6428cb64f48a2300bfe6c300419ca0ae518d08e98419b659ccb3e6c37d4738e1f8d069a56f3618020be71aea8336c2dc208e11b9850f36a39a17c3058d85c6c13e60bf304d585d2c3c7279cd8b9e827d2b39b08db0518824c413426484a8e6c24f43c7241cd86a5883f42e955ecdbeb283672dd9b097d053e83432ed9b0b5b0fa387fd2cd9b0c010fb082b843e815acd868d9a33444214acd85c487e4c1aba0a43053e858e41a96174b0f7982fcc17361f2b0b2985a943d4a0c54b466c20041a36171b0f7982fcc2de6174b0b1c878e415b220a8bba6c260c3d3220e0b3a6c5f0c17860983166056d3659820d5d05e187d64b9f1534db4c687f22c69b0b9321a6d75342f257d4d8bc185bd2ba9b179d042985f8c10266a04aaa6c20f417c609d2a2a6c2e2413d60beb0f7982fcc2e560b8b19c88dec2829b0dc311ec8346abc9b3b9d3726c2d0c1b854e4d867287b52ec9b6105367c999361a36171b0f7982fcc13d6174b3b3a5c93641223da8a926c2e2413d60deb05f587bcc13e60bf30b958346c1b960b8b0665831541b863bb105a45c1361802179d041a830d442917f8d85e18d40cdfe22e3530a4992d41a360b1b0b8d87c6c3de609f305f985fcc191608cb05e5838ac13d60e1b0f2d830ac1356174b0455834e4e7e9698d98528214a931b0ded05c88e5149a91618d86c582e2c3de60bf306a5837cc17d67674ab46cc3746e11668d860087ffc8e1a081f06af85d7c15be0ddf0fc08797cae1a0af33b3a9dc3419b608bb06dd826241b1217f13046822141ae22629186e582362f1271d506b78258c2ce258d50fe45dc3664a60c5eab86c7ffcf01a17dea386c214c3ffe710d360685b4c3da61f7f3b3a954341bfe176317b590754832a0cbeaa86c2c4c6b95650d8bc4831ec3ff61fc9068a8334417f1710d842987ffc19a60ad3067f821fcecea620d0bff82bcc70fa460d847387b9c16b609db06ad87eec2f762db2b106c5d8c5ed641d520ca85afad81b1fff39fa9c034113e0af30fcf9e0362ec6367d17b59d9d48be9700d842987ffcefea0af30479829fc1b7e4ff5b9e88274aefeb76750fff92fd4ebea0c7f05bf9afd6e7a22800a5fac7ffcbbe973f58fff98bd4d3ea767536fa977d6ebea0afeb6fac7ffcf3ea75f58bb18d9f45ed645f5a5ea90752f3eb0b7f341c9fcd2d3eb1789042987ffc174a17a5044f87e7c3daa176305c38ceac5ed609db040e85c9c1b3a767520ea82634832a1fdeb17ac5e2410a60b133bba919d4174a17a505a982c7c3daa1e8704c387d6c19b6096706dd9d9d488ea0c3d06c4987844b662ca0bbbac30042f1208530fff835b416da0a7f06a9826fc133a0e2704938349c16b61f5b066d8356c12ce0dbb3b3a911d4187a0d8904c48b284101225b30fa0505d6fd2a0d151f72579d6180e09070f8287e12eceb49052b3ac58e4cceb41b5123e519d62f3a1fff05849a0e488ea0c3d323a836fcc0c20a3f041e8204c6ba622531ca98c5cac8eb0c3d343a511d674a60d5d17b59f2d2d0eb51f905899bad412c61ee3042987ffc836a0dad28da9cf4413a654b53cdc9aed4d1ca0b6eb5dac20042f1279b921bc85f3c16de0ae506cc8c0ec14721fc90f228236418f61e81066d82b0459420b2304c2546d6135e6705041f506d61002163913789b212dd6b0b892c9a8bdac83aa0b4905328315414520e290614836641b0a163d069e82fd2f96b0cd92e5ac2004118a0d7d0b50827c2a96b08e53b6a592d61b164c550f7994392b16b0853063d859ec19b609db165087f9cd8517f35860085e24d26a51f914008279c17ce1fe705ad8336c13b61e3b0b9d87aec11b6167b06c4826243f925d550434835c4ca6b1fc10fe8514d62fca79358f71964d6128622beb49ac2b54a3aa17e50fc98250c17860d1b0b8d87bcc17e60c8b05e5838ac17560b9b0f2d85d2c11d61e9b39ea95f542e9a5835055985d8ce4224de106cc8b054120a0b590537560d6e06a0bdf20ca8297ae06b4fd504828341414de172f05ac82a6414714fd59b3e90654b67157d58fff93d5467560c1d063f8d9f497ab419504d65cf56fbaa4f5519d583074e3a97dd58fc985d34e3aa0ab30bb19c8449bc209050682829bc2e5e0b591d0c5c7565ed641d4a8eac200415024754a0eac2004160a619505a282a8413e176d58bce8214cc0c273d11b558274c13121fa30f5d826ec2f760b5b0fad8276c100e0e070f7387c142f263b3f1a2287e12b1ab08530fdd859ec16b609db047387f9cd852) (ReplayFast.packedGroup 6 0x34b305ad8336c13b608e705f382a9c869944c38429823cc2ee609d2b461c236c5b620cdb063d82f9cfaca32a0bfa1c7e4c1a36171b0f7982fcc17361e9b259c51d0e3e4a5f54bda1c346c1636171b0f8d87bcc13e60bf30bf98362c18561e9b04558d24c11255543860085e741aea0975059a85cd49b4a083cb8a1c362c45ca1ef31fb25050e18f60d2705f397b3465414e4385c49960c8306784315a482e6c2f360c5b0f79827cc10161eab0bd585e2c1a0a2b6905e785e0cfa9a09f5049495e0af0870b8906828ada4179e17833dc185f0c738e0d1b064887bcc1b160bab2bc1c2d24cf070b4305a883432f7075c05042f82634c5fa09ab04f982c6cdc9943838fc987aac13561ef304f982e6c16362b20b2c1daa0cb305458384c695a34f3715983af4182f7cb80a41833f418278410bd41838b368217afd0756ad2ef657a0e3cda6e83b3ae8217a9d071f9305d585eac3de609f3068d85e6ce4d96a83a9418217a950709b1067685932a507098d291682f7c16e60b253a419320e2d5a0a5eba41d020c1b065c050be182c6c2e3609f305f9826ac3d36569d0b495020e8206165f0bd689f94e6063f01066d8241c108e164706a38369c1ace5302b981d5214180153038fc9881244e6a5c05308182d0c17860d1b0b8d87bcc17e60bab05cd87a6c1c1a1653055982a4ac2072ead05575040eb4060b9b0f7982a6c10063184bb01c5bb414655603847687c8cb806360905265680e3f26165305b183074e4220dcd0fd582fcc16d55c0386c1823b42de94c039ca98d74cbea95403b4c68ed82c80708010f3982dcc2d2a0b950bca87e5410aa2b4905cd85e6c3f36085b062d87bcc13e60bf30bf98202c14161f8b06a585b2c3d560a6b040d8346c1b96092b048d837cc2f960c6b05f582b2c2f167b5d287e827541baa17d50f2b87edc2d1e1fef04af8237c3dbe0bdf053692bf2f5fb1fe92d7ecbe64cb496afd85a18343295fb081904c683294c5fb32d92916932141a0a5a4505e78336cfa9a1f6d1950513f610020b890f688274416221711136c543f6dcfa487d066a85d5410020b8929be82cc42e621f31045882cdc2f6e0af706fb859b4aac9537d8400995f4582a16390b6087a041642663d3dce8c7a2cafb080120be878e43e421e8106609b4f41a720ab918f4505f62fb2595d1bd48c7a2dcfb17890429835b416da16d70bbb8313c1abe1e7f06bf82dfc14da1fe90652826741c4e0d2705ad8336c1ab61f2706a382b9ca18a098d2382521f6180217893ede8790412820c11050882f243fae1637049b829b4194a1fe904c682784146232d91fd096912c77b490538de858e2fb7b76bd06db8323c103e1e9f05cf87e7c14da098d040c83294a37a5f1cb8dedd5743c7151bd8b438261c16b60cdb06ad9baf61a8e50c52d225daf610020b8928ee85984947a44bd069882cc42e621f31045882cdc2f6e0af706fb8380414921fe90b3698392897b0c010bc4924143fd2166d3b9e8350416820cb1055887bdc2fee62dd04075dcf6827a713d329e828e4bc7a763d2a9e5acf62f120c3d0f4187cf417ea0b230fb69c67459416d3d8fac82d0c59020d5caa9ec2d64ac79653d840085f642d821e810590998f4fc79713d8bff8e1f44d460ae6a09ec263447b97e3da71e978f62fbe16cf2b56538f6ac7a763d93149c132ac7b098d351e598f615f21779166087a6412716a3d9b4e9dd72947b1f55211e5c8f610021f2137bc98a12847b08010b36832943e4a17df0ffb85b3c101e0def04c691f7414721f21066c82d643d020d5d0537824d419821e8310ce82fd43eda0b9ca3eec20042fb216c106cc82a643d020d5d049c82c842e423c0104628351414de09e3064282a14433a0b8d05ce87afc3eda1e4ca8eec58e410324edd065287fdccce96edd84cc9b2129dbb0c010bc49f3741a820b41065882ac43dee17f70407829b4c5bb168904c68b762f9bb166d2a6e92374131a09e111ee553762ffe387d05738336c131a09e111805237610020b89333a82cc42e621f31045882cdc2f6e5564bbaec243c14de675d84c6940b28ebb09e12b565ed76167e0c3f0f1f831dc10be0a7704c7834fc16ae0a1f062f9c574ace9755d840087c2411120aa106e087a02b2bb17830f4c8ab641385715d8b309241477b21e6d0ff483294a4ba0d05048285f3c2d5e178304e18b3043d32399906bc828e2a4bb08010bc49a0e4d73a17d90b6087a041142172105909ee7412723c010b578dba41b320d5d043e8590c1afa09631fe187f7c19b60d3b063d92c743f917b9d8bc187a6472056b9d8400828e43e4217610f608330448fa1789061e87a0c3e7a0bf504e182c8c3eda0b43165085abce33b0cdb063d82bec3ff60d270b3387f249c3a099cbb4ed29541001569d8fc98360c2fa616f4bd4ec23b43d460a32b54ecc72450014a9d8b218270ae53b3a6115f254a761c4e0d27059382d6c19b616db06ad836ec16762744b24ec30042f120931071887d4417421fc90b9483222c13b1e833cbc5027676e21e3abf8ed5c74125d5f1d8bc48214c174a17a50f6a55c761bf6650d06728364414f15b1d8f849347411114b1d85c4826a419a20b490fe887ec419da091105945347610020b890f58836c47da1451d8bc4831ec15f61ffb04c387f1c144e0d270b3391874ec3a1fc9270ec34544af9761d8bc485d2419ca7f78a30ec214c82ea099d0f2982c549c9a1feca90ec27043e79621d90418360c3f260df3132c8d40c17e60a431c41590762f861e8320f65e076d07251f8ac0ec200417121fff0b8087c0411020de105f085f843fc2081106a48345c3e2e1f970b2b82b5c3dae0bd7061b8280410921649050293bb2bbdb68393e7c5b7b664ca0e31066888ae2abdb0e2b049587bcc13e60d1b06f585e6c54f971ed85a18d0c464a22482a0f6c357414862970af76c360c9aaa1652a776da4b42cc27ead040c90bb4115a62ad0f1b82dcc1a4a27a3371285d5a85db4f6d0f3982dcc2d2a0b9515a4878dc1736179b0f79827cc2d960dcb1b58974b46c72))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27690697985ccb5fa0bfeb1b9d48b417fe0b730f89834941536099b06cd87bcc2fe6080b0b798362c3e96098b2ba991d72c2e7080105b9834943e260a9b04cd87bcc2fe616f30fa58a2a2f4e70b430bc18270ad4e70a090fa0529ce10021f250577989ceaf661e38a139c346c2e361ef305f985bccd0657473a2398d444192a3368a239c5a6461c25dd2ac39c7d642eb20d5d26998c5c413d5607384719d69280e71f4b1b8a85fcc114629f8a7d9cf8544c0257b3b76e858e2cf670de505d751ece13ce1fe705ad8276c2d0e167b2ad987b52c7671e3b059d82d6c2db609e706c39d6ce89861ed4aad9c5e241bd216e90fe45e6ce2f120b090f369a0e445fa37091f809b01419b60c69046d94be29d670ae306be5dace2f120e27059382d6c2db61fbb059d9f74c3f9172b3860082e847dc162b3865285a2285672c4515a45f2cecd9a2db2ae59ce1f42ffd6cb38b1c878e473821f592699592ce10020b89059885cc43e6208b1057b837dc1c020a4936d25fcce3f26169305499e4143e466778ab99deccc3fe633d11b545ecce2de61ff30f798202c1a360a9b0ff582a4c2d2634150b1e8f5429a6708010b4c87a647501653384828d6941c1d793395288ad22b2670b3f05b987f7ce267088d171a9d48ac2670ad514009027414615e3384469900c98654e33860085e242f3a32d917cc8a3243e820aa9041885e8414ea09753de982af43e4e3ac9045a530ce111a621d367c8346c2e361ef305f99a0ce1b16168b0ba595d4aa067085515a482e6c3f361ef305f982a2c1a960df331de59f4e111a6cf8a3e9c2234c6f17bd385369ca12b7a743052aa15af4e1c060c74a5e9c30042f3a0cc306f38ce34b7997dd385c8820c2bba7080104dc827042d7175d38bc48214c3f5a2294a2e9d1214c31a3390ace9cbe1c2d2569d3960a833641aba1e8335f05874e3e4a56ad14008279c3fce0b5b04ed87aec2cf64742a369c7e4c17362c1116635ab4e18ca0a9913009c8f4582962d38f38859c486720b5b0bc38791c917174d3a7299160aa9a70d99123e5934e3ffe581d20699464cfb120cad04c6836faa1a720091dec913f281a71fff37a99148c1b7d6f53a3a999d4cdf257753b46199b32aea7339131de59d4e13c27d88a3a9dad4c96a6452306bb5ad4e8a460cd6a5a9de94c730a212126919d48ced727d89065687e3c3cbe17bf04df821fc163e1fe90b689944c64a60cdb046d836ec1a8e4e5325b193c4a9ca708d514008dc241312275d04f35e94ed4a645230f2f5a94ee4a645230fc75c94ec52608192a295894e2f120853063d8349c78820d6d05b685a72a8a74453229182c7a88a747932291821fab0a71f93054d87a6ce0a71ef305f9827ac1736171b320e82f0adf2775230f4d82fcc2e36609d0be151e4ed7267993229185efad72717890429835b416da09bf06d787a74ce460e270593830bc16b616db06ad88f92f3273f01066d8236cc3267d8928c9ca3f4ea456193af498a004b79a5f12af49dea4c2f861e8306c19b554507616ad2e495ea4e2e3654b905f9825dc3d364d232e4958a4e120a31e93391826bab9277e830f9297c4c75aa0b9d0fb69b3e4163654b904f987dbc2cb616a325119fd0c1b2a33b0af89c26bca9726cf8a789c25e4730a21213a91832b4f0265f7132899fa0c3e4a1f6f20ca8238c2ec6633904768360c2cca54f90be15944e4a7217831d5490c8c2f860d1b058d85c6c3de609f305f98306c2cb60e0b0ba59c84c14721e9906ae90554d4271f2304b289952e42708010bac87d643d020d5d0f608328cd3094c13840082d64147234530b608da02f0270c010bc49578c2eaa7013b9e892f8c101217f10fa08af143f921fbb043d82d6c3eb61ebb055d8291c81720d88a5f1c214c13123bf10f5d836ec1a3a0b5b066d8274c3f767a94aaf1dfa0c7e0209550f928336c108e0ac706e38329c2f1a76e33f71c30042f3a0d7524e2825d2edc77ae30be18e6041b067438bd71c30042f3a0d1b058d87bcc13e609eb070d8306c9ec6083d043e8d7e43efa177d06ae828d4116a092d065187a0c13020b1d34c287cf474f20d9904e753d8e2f3a0c3d055e8357459820a750fac9298ad6c708ed2a7c52d8e2f3a5da31cc29d48c195a68632a119908c808a78a322c18336c3e4a0ac706e385e34a4c609cf0fb782d6475525aa333a6820f41a360c3d059a87bcc1aba2cc1053a8386c94c708e3065a835f2a4c716a320ca82d6411c66463041782a64e4462f61160a5918e2f3a5aa3041e830f4aad96863860085e242f3a085306b685db4137e0b9d071382c9c16b616db0f6387c9c1676554326a496a8c1322083d0fa082cd4136a0a74aed1c5e2410a679a306b6836bc173a24491cb25e68ef146458304aa87c94c1461f2f0f6785a8c1532722306328346c16367f430f79827cc17065754ad51c30042f3a35f90fbe85df42e6a30a30b965f28e2de61ff30f798202c1a960d1b0ff58b9643c7178a38bc485e441a0a4d493fe69bc8c67c160a39cb28ba5461ba33e0af91c24146d396f238ba48c37472617723a35c83002ae4716bd0f2c59c8ea9720cad0be182e0c1306283aa591cf8446c427fc33be189e128647234915a49dd34b6996d238bd087d029a4716ad3a91c5a4c3e460ca3141d5148e195a6378bc91c5a8c9445592386c49b88c78660a7b0b6d85d1c16e941238bc48367414d236f8b711c26241b120c0104048f0cc3e821fbb0b9a87f04ed994a23bda19fd0ae4471f9305e185f0c1706098322489f844136638d120ca5508e17ce4022b211d3b0cd186280104f382f9c16b60cdb0f238329caa85402394009050aff873bd90ff98faa442414fc3865296bf2ef870b89122085944e7863da9123488ec450820b48b9e1c200417120beb0ff582fcc10160b8b0ff982d2450821e80b2e1c27ac17d61feb0f7982fcc10160a8b05c587fccb63941c3ad6182002fd870d472d2257b0e1a3a0b1d29a653b0e151a404520a19a30c19b60d472aa156b0e1baa0bd50bea87f549c8552c386ad8236c3db6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2324adedc2facace96bdb84469887297b70b7337c95cf6e3f2644fd2f768a4a287b708630fd195532bbb70c010bce85b44dd361741058c87c6411320b3704478353c119e178104c782634104a56daaf6ddf0144e6a37091f4488bf2adb70a0504f09616cf80a3253066d822ec120e54db048797c8c194a1f250b6782c3c16e65f6aaa6dc200412f2775b065287c942d9e0b0f05b995ccc80e60de505ac8b0542c7216c137b55dd6e6e1222fd186e82dc41ae208853aad9f96c1bd617eb04f985fcc12561fcb05828379475e1755b8bc48214c141e335d0f6a8c8f4480a1f85043c87f241c6638f11ebc5f96e8cb60de505ac8fba4ecb71ef3068d99f4accb708e5114c5196e10020b730b4a8ad241736179b0fcd8216c4692553d0f79827cc17e617f306a58372c1be60acb2ecd5616e1002090506828243c141e759b33e985a5456920b9b0bcd87e6c10b623490f79827cc17e617f306a58372c1be60beb056582d64bb372c150b4c8c80ccc79759b868d85c6c3de60bf30b79827ac2e962fa906f282d64582a1699054c8f862bd372e5d07185ba6e1712429b04a485edc19ee09f7063b8263413c276ad0ffb83494140a64b2a14dc30042f3a5ff33e8d9326e106a0c350fc09926e4c520c5f0bc48278414ea38490f238251c1a8e0b470baa8341416b61f5b066d85b6c3f7609e70fed834ec1a4e32a105dd836741b1208a914645f46eaad617c50baa993ac131a46eb38f59986c140a088d171a82c24194a1f25307c85e7c2cde17f30b4982a4c154617eb14f25986e140a4a1b0b3099f4c111a666aa50dd57acf835721bb10d914d42ca5621b86c1859944cd57c1b85c487e4c194a67d304468346c1636171b310e957b43de609f305f98362c119609cb0435827ac17361ecb04d5859ac2e965675211e822541bca0be50bf2829bc1692165304148374c1b06729d110185cbaabd767d304468b8d41a36367d0b4987bccc0e571eb85028c7c42e360bf30f4d832943e4a09ff057785a4c2d4608bea375c2dccd5d60ca504ff5abaea0d60ca50bcf5cbae2c721e39046c833646a3d7ceb84e187a0c2f060d5d0b6c8a082a9d71f110594593ae183e163f247582dcc194a0b3ea475d4dac140a0ca50f9282cfc16de5f6b844697d22ded71e810b9099f4c1a36171b0f7982fcc1c561e9b06a282a142d25536b8b3082814194a0801059f95ccc3e4a4fb305b7555ae104a0a053da582c4cd0d616612c358307c2c7e526b0b5782414a0d666cd3ea59d9ae3e1a566bb3e9999aec43a466b868d85c6c3de60bf304f585d2cace9526bae358223484d767d310909b6aab8d72b4905cd87e6c3de60bf306a5837ccf0d70beb17d4561ae131a4c84b435d81acbb566fab2835c2234c805606bb755824141a0a4fab37d5dffcc2c7d4fab84469f6aaef5716f306f987fcc45d21ef305f98202c112a0b790b6587e6c3fd62998bed5de6acbb577ff3060f5b6ae1a36171b0f7982fcc13d6174b17d45e6aeffe616af0be78eaa416862121219199d34fd570d1b38c585c6add57675d060f858fc98666d65341c9e6cc3e1a621d2c2999f4cabda614927418346c1636171b0f8d87bcc13e60bf30bf98342c19160d8b04658272c17961eeb04f58386c17361e5b04a587b2c185609ab060d8596c2e9608ab2b3a98caca6570b43260958cae2d5e0d3938959f0ac3fbd6d2b84009dd2c3d0217510b6087b041982170d359e82ad41ab9712b8fc985e0c1b061e830be78e0ec2ca63aab06ae822cc5ed65a2b292a820fab45708530ba69cf4413a60ae534aa85f94e7e97c2b8bc487e4c10a665cb0ba69cf448f96720504d487f243f760b5b0f5d82f1c1c4e0989399c830243ca60dd31c1d8594c17ca7f8ca3e5c200417121f930fff87e2419da734b3d6587a04ee96081d048e822cc1b666855233a5972e10021f93041f94b2c19da734b0f4087c84582a7acb3ba5830742ca60d6513359ea7418b20c9129425eb2e2c86383b06ae87a8c1aca0a32a965c20042f12720504d487f243f76087b05ad87d6c3d760abb04c49432c3d020d21052283422a19708010b6087b041982734b359e823b4432d774b840082c841142170ca3a5ddd34b5997b4ba1a58307c2c7e5932a5a5c7f941239734b840087b0419820bf4a1a5c2634aa957d4b846d8336ca8063b61058a8fc92aa9709e139258327c2f3e0b7338a597c8c115d714b84bc9e92cfc963929104a5f92e1a36171b3725c7bcc17e616f304f585d2c920a2fa8bd25d83e42fe639290f8d88252e497778b05b985a54172a09ff28198ad241736179b0fcd8216cad5a1ef304f982fcc2fe60d4b0b658346c1b960df305f582b2c111a537cbbc5dfa2c13fe638ab3c5c7e4c2f060d830f41824e42ca60d5d0fac89512c7170b092b56824141a0a0a6f0b979d62e1686088d33e98d40c75520d1b0b8d90c8ce3171ef305f98272c2e964c12bf45c7e4cf1160d03058185c0c10ba0c5d18f88346c1636171b213987bcc13e60bf30b798272c3d96174b2b568341476d20e2f26099d1caf1175733280594c2c161256ad04829c4cc3d5d408b840082234cfa62d252c299a0b416362c150b1c827cc2d82094b0555826acb415530b840087e4c111a713333e98b4945f0e5853304e8346c16361f1b0f79827cc2fe609eb04a582aac135616eb04558bea4841617230be99a0b4582a16c12d05c7a0418b20d35059082fd4117271eca105c20041712400b3a1c834f4167a0815051c8fbe419823d2705fa838a45ffa0c54a805c5a4c111a5852a005ccb445ae17ff384c696bf2bfe71f9304118308c14460a5304ef824fc131a45f323b985984140a63730682834bced5a0bff05b987c4c3d360bf30b8d8aa628be717c50baa82814d1e616611f808336c2d760dbb0b928329417fe263905b987c4c10de169b10ce827cc1b3a0b9d0b3587db4157e0c010bc487934149a16b1051a82a24709208613c79c29a4185a0d08b479c2004194a0bff05b987c4c1536099b0f7985fcc2de61f4b0f92989cc3ddd4773850298dcc1a0a) (ReplayFast.packedGroup 6 0xbab0f758386c17361e5b060d8382c2e9608eb0fff82d0c8c8e73073909826b2b02f1fff059f83294f2ce16af0b68824142eea68393cd987c34c43a55ed30a499f4c9d060bad06d68346c1636171b0ba687bcc13e60bf3068582f2c13d60b9b0f2d830ac13560c1b0b2d85d2cacea70e733738336c1b760d890b589759c148a42e705b759b9e2f120c7b057d87fec130e1fc706938599c84721fc8a173c236c2d760dbb04c490ce47c8a3a6905ad834242fb61e3b0468821443fa170e7a28e8336c11b60dbb04c48362416e216b12eb382dbc160a1765219c91d0c16b616870f6a82794162a174504b196352bacf1f93310d9f4147076165317b583074da55796784bc87e4c3ffe64672a339e6cc1a0a17cf365988d241a96174b0fa587bcc17e617f305a1827ac1c36171b067587b0c1b5a1e8305c183574b0e61653055a93acaa8cf1f0d21355919e90ce1f0d109082d0cfd5667d2a433de6cc1a0a088d3cd55819e127e57a72482858fc183e6bdaa7d3c2234ec9977a79ee487f22af4f0c1f3dd359e9e2f06474b0be15ee9e111a163f35d3d769cf9467ea720da98e9e2e960bf30b8d99f4abb4f1f9d2ad382f0c6a06664caad3c29f42c720d4b0ba587bcc17e60d8b04f585c6c672238c525665fa9e1aba5ea7bb2d827aadd4f16f31a818ad643de60a7d1a7851a9ea44e6aa7315382ffad54f72a73153827fae54f7ca70bcf98a9e15e6098d3b565f29ebe8e0a0504c69f49a994f0c010bce8236c1b7608470b238351c194e603b112983624131243052b9387d0410c21e7505de822d2ae4f0c010bce826041c421e75057e87ed2964f173b0f5d91d0c1b1221d306b85f49ef44e4fc30ffb82234c292643b33e98346c1636171b0f79827cc17e609eb05cd8596c2e9676750fc987ffc175a0dad0f929c86c1bdd7a27bff987fdcc7156a27866d9fb0a944f0dc117785c89e672247baa913c2c4c140a5826a113de09ccfa57c27aa5d87e4ab84f0b890fc9822543fca081505a49d80c2ca57827bc919751ab04f1f9337638340c16060cf718f88346c1636171b0f79827cc17e616f304e582eac1356174b04c69471cc78e088d21e358f1e4fca60f0a1e3d371c2eaa60f120239001a9b8f080122c1929cc982617af10ce82e741b3a1f6d040e9d21aa38f0ad519298336c11b60dbb27295bb1e2da240c73d08826343d360bf30b8d82234178617c30bc48214c1686086f13b48c134433a5bcd05ce836742f060d2f15f282afc3c760cad05ad87efc3f762c94a063d7fecc68e5f47846a82b54500209e705f382d6c19b61ebb046d931ead68f17c31cc087a0c1b064bb0b1a3c2234131a6146bea3c23b45a215d478fc987ffcc29267d304d68346c19c61ef3044982e6c114671478b2985f94b2696147b42385ab41c3e764caf23c7bcc17e609cb04f585d2cc00d6647855a8e30a8c8f080105a199e2c5f5264473ba587a042d821ec1160a87d641aba1f3d0b898c484692964478fa683074119a42f9388a5a11eb70e08db066d8c94c2eaa4afaa023c791c1a8e0b4705ad8336c2db61fbb192982eec2eaa2db2adc3d5beca90e1e4706a382d1c16b60cdb0b6d87eec1a4e3253195082eec1b3a0905068287db4103a7a4b33e993a0c1a360b1b0b8d87bcc13e60bf304658272c13d60b9b0615826ac2e967c870f5787b3c8e866ad337aa5f21e10022fa905a199e2ce90f774b2a835521e5c6a4887307c85fcc2fd61f1b111a5221ecfa64e83068d82c6c2e361ef304f982fcc139609eb05cd8306c2cb60e0b0ba59941ca6562fa8b983c20043ffe2c150b6085d841642774b331e8b00496955507b9a587a02ca0f1f9323039934cb6721eaf048288674c3a60d9d0bb78207419c6089305518228c2ca617e526f05181e2e9a5b39200385d543e4a27350400959d4d3a616c10bb09e01c1b3a3ad50f979901e2d464407b10d9fd0af00f0853040e83474ee9609d306e98e0eac00f4c132b3a5001e180270130bc457fee10020b8904a4838041a02098d0446997ec161217612afd99f4c1a36171b0f7982fcc13d6174b0b1c9bbec3c7155fba57d94beacbf70a0b070587bcc17e609eb05cd85c6c178617c306c187a0cb0aa2380b77dc7c94a9a60ab6bb7dc2354d7e956fb8b7987fcc3de6080b068d87fac44694afb846d9aa749e7552fb8bc4913ece9f60dbb1fc08336cbd865f70ba7dc362413123c332fb8513ee3f76087b0b3d82d6c3eb609db0f5d8791c15760a470ff383624131228013b9197dc2cef75ddb0f398795411aa0ad5140082bcc3ee609e705f387f9c16b60cdb04ed87aec3c8e09a7046d859ec111a497ab4bdc5ca451b9497ba0bd8233c13be4e7b049f505eeecf60d4f066f858fc9cf77303263d5d9ee140a747b3d3d898a4e6757a7bae3d85b3c131e098d25e98243c730a0d253a9182e3ab8f766cd303d931ee131a74d2ba3dc223c2fde179f283d83624e7a24743061285ac4f471507ba8628307ac0f7098f059f9cf448e860b6f0fef87f14c9a557bba89d9eaeacf770b5b0bed51eee10020b89054a83654b3761e8106a882be43db21ea106ae85c3417520b4907148324417ea173d19b8566ee10020b890fff8224466e21f9905e08357417ea0e29067482ea41b52170d04be82be2f577621d365d8215456920b9b062d87bcc10160b0b0bc5913f2d9771f932d1d88024a9770d8b0bc5992d43de6080b068d8316c747970bb8bc187ae2a177172b045587bcc2fe609eb0f8d99d329e77178906ad8dbe45b620b5b05349f742b6771f2506c498b4c1311733b860085e7419860835061a823743dba6bd3062f5d4ee17361f9b0f7982fcc1a960df32ded5a4ee3f2634930f718594aa277621d1dec584ee9d86404521825f8ee17121f93062a82f942fca0b490b2985bb467617a3ba3bc82002b4771f93310e9d0ec3de60b0b068d913f42f86178b325a8360c4ca1743b86c582e6ce7b5643b8b79837cc3fe635030f7982fcc10160d1b1581580ee194e0ae72ad25ff6e130e0d271950836742f1208532a018ed8414e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2705ad8336c1ab61f2706a396f4abc5f172b372587caa9c5f0aad3f025d8be10060dfeab17c356c6e86098906c49e4dc15aa5e76a517c7a742daa169ca917c351c168e0cdb0b6d834ec177672b304c45d0be1032542333bd8336c195a08bb06dd8241c1a8e0da706b387e3c13c20cc30701835d412ea7dcf05aa8235419e60d8904c48298c185a1f851e90837b41ae17dcface785d54120a0989061685fc41b3a0e27381b9dacab39f498d0bc48cf849a9217f505ce8389c16b61fbb0fe485fc445fa0a890f92835c28d9f088d27215eb3e10520b64ad67c223483856acf85c487e4c630a7e39054d85a6c3de21ef304f982d241736166b0b2987c8c15da0a4cac67c5ec42f8168cf85c4831542e8a0d65160c5833e3f260b4339e28594cde9f0b63040a9c03aee9f0b43340755d3e16260c772b478336c18f60afb06fd8261c3f8e0d27043382f9ca29e08e70f7382d6c13b60d5b0bdd9253af29f16af0be785e0cdc99494f850f829dcf965514f86ab829dc183e0a1f042f824fc2c7e0a050f469f13ca49e09fd05c99dfdc102652c333665493e3ffe677b21fb836b2f89f179d04298330c124a438f04e985f8c1a3a0b9304c98267413fa0cbd321d8210c920a590f0f1c83264d71e0d050bc487fb48c3a382505548e5a2d71f17cf328785e0c3d325acd254e50e3e9d1e09fd1ed482ff42f2609eb05f587fac16461fa30f7982fcc10160b6f0fef82a2c10560b8b0ff992414e51d4e8fb21d92414ec1d568f846d82814a91e09fd053b8287ccd9a77f6b947c2e24176233910b8487dc419e20b491a8f829941b09548fb2fb9ac3c2cc20a1f042f824fc2c7e0c1f053b99dec3ffe0825244b988745692490505cd8cba41b59470f860085e2419620d88b587c29dc143e08010b1f9d43c1baa0bd50bea87f5417de4e0eba87c2094127e710eb287c5f3ccf4e1e9921595643e1a961ef305cd9b83ae21f753b060f9ba9c569241cd2f53959d2dc1f2b4920e65383e2dbe4e42bb07dba9c8fed560fa7fa8214acc1f080306929489ccef55a0f857993f0ad41f1e990b4c9dc12e41f08db19f48336cc4a5420f93f2967dce6060cdb06a38329c860a7ee2b207d1a9ccef5440fb1299508af01f71f704c6834fad01f24b106e15203e1286700f860e82ecaa01f17890574827a43f917ff78600835d412ea0e2113615dfdee7a26061230698d328fef79f73f8b5efde10020a19070c824642e1e0acf0692994ca87ef176b0f7982e6c56926148a6fbcecfc547975f7a49682f9aabef0c27044e597de1bae08372c0e5e7deea762b48acfbc31ec1a4e0be73ae95c7de2f3a08530fe18248c1a4608d3061b837dc3e9e099f0f6f85bfc3eba16dd04a985d4cf9ee0d3ea97bc5ab497b562f78f1d8389c6a017cf7858495ddc2f8a1f250652827bc2ffe0a05040182dccd1ef088d23db523de18021789043087d0418420931059d85b6c164e78f306ce55dde2f1243b7056a82bcce8ee6a7706c4979dc568a1e3b049d82cec16b61f5b0b6d87eec104e17c705938f0cca2ee17490454822743d3951778bc487f2414d22b5d0f4e579de2f120d5b046d82d6c19b61e3b063d838c4d2f60930b53bc5e243d760dbb05ad8336c1a760e3104989cacc10d23b08ba3bc330c13121ebb06dd82eec16b60cdb0b6d8356c1a760b4705d3838c412620e0327dbc30041aea097506109b48a8f6f585333e9957ac16365d4704f985a8c2cb64406a1dbd44dc13265cb305b982234e36e22fd0ffc8241418de0803069288484ea2d71b786619e4dcc56e0d89385b87eec866e0b5b0f1d85e9c2d7e2b450ffc83414104a0c4304019648cc9a562b7866187aec1b760bbb05ad8336c2db60827069382d1c174e0d9d07019a4dc12e970b786c491d0c786609ef043f83894f66e1ff9068282cbc100667230b5f5ecde2f122b45186e82cec3f9216db05348fa52866f1fbb05ad85e1c3c8e0bc70713922e4173a0a710ff65e4de1ab6392120915a4de2f120a69061682272a26f1789057387b9c60fa0cdb04ed8349c2f763fdcab1bc30042f120a710fe08a782b46f179d04c487aec17760b5b0b6d8356c198e1ec705a39fb8c2f1a0a750b9682af44cc97837860085e241ab61fbb2cb25c0de15a20b5b061d580de3ffe1e3b069d82d6c19b61f3f06ad87eec1b762db332695ef5ecfa6088d171a95bec1a360b1b0b8d87c6cf84e55ed30a493a0c3de609f305f985fcc1a160c8b06258232c1796086b04f58386c17361e5b0445830ac1356166b060d8596c2e9608ab069c9e35c81ae1f552af5822b4e9ae5b970f929135c11dd74d78fff87c9419de44d7b2039751af1af0cd5286b9c35cdd2e7b96b86bc24141b5d50d78fff82414175d40d7b5cb83154a2ae0b8d374b85fa43f260853362b87d4ca6ae383b0b2982914cd1953578fc987ffc1b06166506b28bd943fa60c3304498238c1aba09ad0400858d41a9a57970f9e5455e10020b890fc991f4c8b2e165306c1835943fa60c3305a48224c143a1f630b6687ea41aba09510f40824d4a43a0bf4b62bc2e34832e08010fc987ffcabd6422704d699e5c1b060d650fe9830cc112608e306ae858d41a9a30832bcbc370410e16797b8cb87e4a8f2f1fff051f5ee5ecef65b97a3539a25ad72f0d6906ca88024dd2e1fff3acb829fc187e6c9704c694a72eb2f41972af599a5cf32d459785b1964d2f32f1f930fff826b4c32e71979c1d92fd42ca5619786c19f51a832f677b235393c5cfd056e9784569d48c50121fff0f9f59a5e19c60cad3c9a9c454ba8e1643055a82c14c97217451dfe833342e196c978bc48214c3ffe0d6d05b6829fc187e098d0f4e5a25e18ee4897b0338307c127e5f16b04bdb6acd68d40979d5499d32fe2f466b33e957c5e2c7e5717278bc2bccedf67d88ab8bd605c162679170f9282dbc111a28fd33e99751c844e41950b51836542ec66b633fa15d45e16860bc3068d9791c2e357917bc0e824142d5e088d2591884841a0a17cf1d5490c8cce9a0d1b058d85c6c3de609f305f98232c1396) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43db0429654062da2675d06ab831dc2c7e0b093c7f820943f2684010b30b180413fa3da9041c9f5fcefee09eb06f582fac3d1a1ef304f982fccd5fe0d1b06e58332c3f360b4315a48370c2f060d83049c8d5138c03677b384f9605cd0720d730b4a82e5410aa2b49236f9aa7cc43a0b9b0bcd87e6c10b616af314f87bcc13e60bf30bf990e0c14161f8b06a58206c1a360dcb04958246c2f960acb292e610063fbe88013fed959fc19b609fd046d99b34fafd8801a44f87a34cffe6ea7353f85abc827e66cd046d8336c8a3a17cf35c799e9c933e1e38b3ffc20043f2609fd1ed4827ac1bd60beb0ff587bcc13e60bf304058302c1a360dcb05c58332c3f361ff315a49abfc16860dc30bc18360c1272165312a2820543fb21759067c87a0416a21e353b779c812d5ff17890b57904fccd9a0d5b046d82d6c19b60e27047399b9c172617493df49c67af1ff0c010bc48279c17ce1fe705ad8336c13b61e3b0f5d85a1c178e0e27046d859eccd9a62f704c4836243d1a21d31ca792c9ac6ff590f3edf50dfe1532467ebebfdff6c9e762735289b88bf46e120cdb05c985e4cd4ee7b37186e8329c72ba2ee1236f99814480a3d78b73fc35f4b27e7933048d559feffb6492d3cd9519fe2f060c652f26569fe14ca524cb53fd825c56920b9b0fcd87bcc17e60d4b3c35571fe111e17ef33ae8307ae8ff51bf0b309c6fcd0fe17ef2cdf8307ad0ff507f0bef966fc167d507f85b997efc151e59bf0f4757efeef7e09df2cdf824faef7f47bf066f966fc2c7d47bfb6df831dc1aae2311042f9027c164a0a0504469ae9afb7f629f2b3a576fe112a2202b6dfd66fc4c527fdb066d8351c1b4e733abcdfc7994b53d59bf84c69cc0c44627fdab8dfc2784131d51bf860085e74c57e1741060c82c6411321f170b4785e0414820cdd04ee9d77ad57f0cc304c68c94c19b649deb15fdf2fc151e4e3ebe5fddcfc18be085f059f82dcc1aae0a05069288c44ad3d58bf8fc9827ac17d61ef305f985cac1a361f9b062a8370c12ca2754bb9fdecfc8b05573f85b99983ace7f0803239fc2234cbed7b3f860085e74106a0c3513148e122a67f0c8d3d778f6a413d60beb0ff587bcc17e6080b058582e2c3fe650d2ac9fc590c1afa0bc312588386aa27f606121829dfda827f763f060c82a3c3e9e4e3fa2c187a3aec7f7e9f2d1f827542d1e4583042f568fe111a723f0f8b93a7ae47f0c010bce9bb7c2e820b19044c85e0414820cdd04ee9d77cefbe098f2c1fc263464a62593117e8dc2419b60c090bf88c3741176665b06b85df7e131e098d3e028c94c4e6a5137117e8dc2419b630dd045d85aec1ae23e890684834547b1175df866185b3c131e098d19298336c100649df84238351c1b4e0e0306ba82e3ce85e08b4b76fc5dd4b33e45833e6f9a97c8dbf66e7066d8236c1b7608fb0fb382b9c1b125cdf04c45f37e4622781cae6fd937c2e9a77f72ba7827f4f36564dfa6af829549ebe31cb05f887fc43f76087b1f8d82d6c3eb61fe32afb984e29ebf675f269c85d9485cd675f8bc48214c19a20df105348fc6cc2720b5b05fd8279c7c7a09d30699937da9abf0c013e9c9257c1a2a0cd106f898eccca6a1f40a4afc5e2410a61fc9269c87eec2cf60b5b04ed85a1c3fce1ed5058a8274c9bee17a32c5a5a97e2f121749341c827f4462248e93bfb9917ce33e7b9f066d93ec46e01645f8bc487d942dca1f2906c487aec13760dbb0bdd82d6c3eb60cdb04ed8279c12ce0d270f739efa4d7117b9f8bc48214ce33e0cdb0b5d836ec194e0d6706c482624bcb20a710b948342450de5a010f298d012b33f0c01264d85e72933f322915a45c67e144e43ef058a948e4fd297e9f8bce85f743fba780ea74fc595c8b060d56ab4fda25cbbb5669f85c4828a41c520bf4ad4fc324475b16a9f8bc59f09c10160c5b15a458a7e13d60beb0f7982fcc1a361f9b15a499f4aa93f16431c1d835742cca09a33f1d5a27ec4361652a44fc5d34ae9d709f8f469dd4cdac9609f840c99dea813f0c7706ab878fc14ee098f062f834fc143e0b57060f87fa4140a411f056a824141a0a16af0be7834948a3e08ad2b8b99b342fa273eea28fd9dec5012258b3f9982a6c3de60b9b0f2d9833a823f178904469607c11aa280104f38379c17ce1fe705ad87d6c19b609db0f1d87aec147608db0b3d99b34c0f60a9d07188d754c93a0ad10ba48c512b03f4fef06929007c115a7e830b30959aa803f677b14048962c51fa7f32a7f7c5f143e4a0b6f3df78a3f4b3a57bef84569a25c2cc241cd39755cfbe4fca7d88a9f7ca004ebee4f16a1f7c31ec130e0be728079d6ca9bdf09e705f387f9c16b60cdb04ed87aec11b6167b27775c7be3f260c55040a8594c17061ec312cc8b3029ddf66cd2b575dbbe3e2258ceab77c7e4c2ed6705304755ebbe191a57baad77c5e74860a44c335828e54aa5df1fff0ba693e9ce2de0905068282234175e0a2f310e9ad1ca1763aa9219185e0c1a360b1b0b8d87bcc13e60bf304658272c17561eeb0f65826ac2dd60c1b070585d2c11d608010fff82d0ce60e1f210bec87d64e4261e8106ae826b419821ec134c2890048415716fbcd7820041802179d0fff82234cfa64e83171a990ec1a360b1b0b8d87bcc13e60bf304658272c3dd609eb0b2d8382c2e9676af3030980dc126253af26d787ad4136a083d0fa0830f4118228f90b4887f041aba1e810517836242c860ad933d3836ece60e0cdb1b6282ebaa75f1e4705a382d6c2db61fbb05dd9f2ca9b5f0c01053a830843e8272b32d1b5e6be1ab60b5b0f5d82234cfa62e35058d827cc2cb676af04c4979dc1b1176afba6b957aaad5f1fff280791d0c3f8a0ceead57cf6a417fa09eb06f582fac3fd61ef304f982fcc10160a8b06a585cac12560b8b0fcd87fcc67222b49248299cbc2e120cf10fb88d47c54820c3905328251418a9672f840082e241b621eb10f4082d2411b23f590642830e2865f09b5048485cb2ba5f0af32a979103c3eaa6a26aa97c5e2410a6613b06b682e741c4e) (ReplayFast.packedGroup 6 0x9053a8b832bbd1c3081d0fb69f21b91c37517065791edc3cde9f61066d8236c1b76084706a38362413121e71245c67d861802179d069d87f1c1a4e0e310498823446a121f5b04dd8251c1b1209890fe08ad14123e1fed06ad9934c945e0b5b061685e1ca7e193618fcf82bcd46c31fe906528263413c27ec3066d85dd43f8e0d270ff682e731ac3080135a39a9fc1636171b04f982fcc13560e0b0ba59cd2c2ec21f21051c7a587d94286610f86826341032ae6111888f6a5ccc20af304f585f1543021ef30682824141a36794ed730d9dec104a966140d094fbd4f82b4a0cb30d3e9dccc30803118882bcd4f818661ded0b6184124a081930338200c46223da90ffe82bcc13d60beb0ff587bcc17e6080b0fc585b2c2e560cab0f558346c14b60b8b0fcd87fcc6722490543a0ada041a0a09050be785abc2f06eaa0ec30c249413c2081933079903d694209fd1ed482bccba5e0beb0ff582fcc10160b8b0ff98ce44920a0c010bc49083d2742a181196c96914120a0d0506ba8336c1076163b069d831ec1a4e0be71950836749c6609810610bd304106193a18452a0e85c9029b410fb760e873682176efed0c200c9f4dbda1840c85dd5eb4209e13307a36839b431ee3240763686b41ef8a0fad0e0684167e0af30652bda041a0a09050be785abd6342166133668cfa413fa088d041291d2cd68db1a1a89bb068413fad7417660ad303834308252b4f6068616260803204f6fa861802179d0fff820d4186a081f06af85d7c3f020c5f0ff4898a4c93609e1056a8e123f543bb4119c8a6d0535433da927d37aa86111a8f40d550c7e4cfc965e2f11a49b2cc3d860d4b05a58350c3de609f30b29827ac3d96096538f77b28616e6fb20d650c5e2410a60d6d05b6928bb694317ff0bef837fc10320b3f0502bec85f143082504f09903c13fa088d04c6b8284120a0d05053785cbdba823da8f050c278418023f0132118336c11b608bb0b5d836ec1a8e097506ba9394cb67674d30b92923dc151230dd0710835c3f6431e730b4a82e542f2a085515a482e6c2f361f9b042d8316c3de609f305f985fcc10160a0b0fc58352c2d96082b0f5585dac10360d1b06e5824ac12360df30be582fac1596178b7310837fc2ffe17df0446820647b52677b059f82635ec4209e11f808336c11b65675040087ffc920a0dad05d69874d20420deefb10c24141a0a0a6f3d3985cbbcc43179d0429a90841bba1f0304418320c7b52088d0f1f82064131a9c210b309cc0c5f521e390b1c8236c3f5ef021066d82414fe399c21865288f74120a0d050fd7824bccafa1783051c89ba41385a4218bcea20842fba08190652972cc11ce0b5b06ad99b34f01d88219ed4ac083e0436a0f04006c08610320ca56fe064086e47a0a390b60836643d020d5d04f19e8ebbf83be8104829667d1f821f0d43e063f06111a97c104f09dab3af830b43418065f062d5e715d17d469f063e1a262943e0c26355a81fbc1860085e743ffe1741058c87c6411320c970f9b8323c189e164f05a78333c2f020a41066e82775db82166d04c77b7073502a5c10baa87d54194a16cf04018263c13c26abed2e0e7b0416aa0ad50b6a833cc500209e705ad8263c2fb61e3b0f7d85e9c2f120cc30bba8210c10f209e11b84824c42e520850cf60eeb042d9e0b73436083494100608193a3f83414120a0a0f3ac58243b0d831ff9040c9d1fb75830b13556087fe41032be80d560c2065d5020d0504828283c121e17830412822341686830115a48370c1a3623d93acd7b30619b60d2705f38afa46541f4c18b3482b4369830c010bc48236c1b7666cd06c482625be8288c10418821a417421f4105388d923118317890429824ec16761f5b0b6d85f1c164e0b9d0499822a43fd9df4186008bf743f82783733dd821431e830dc37d80825944561d7418bc99c83ccd9a5136d3a0c7fcc7d52621cc3a0c229536820b6edda0c2e2ce49a618ccda0c27ac1bd60beb0ff587bcc13e60bf3040582a2c3f160d4b0bb5824ac17161ff374a07750613d617833ba77b50616867cead6a0c29dc16ae0c77040c832957d020d05048285f3c2d5e178305a1a0c045692414d3cd57a50610020b890fff9970cce5e17090fb8833c415e20b490f4087ab419da0a652a757790618021789043a85e4c11ce1ee705ad8276c1ab617bb2862832c4156262b2c320d1a541ab5fa41860085e2419620ab10f447a9063ffe0d5b046d87b6d5882395305ad8336c13b609fd2d578239c17ce0aa70677ad4042f25ec418409836fb58831fff06ad8236c3db60b5b066d8276c11ce0be705539130c860a634d06df87cfc155a45d2d420c22349d1dc84186008330c19a217f90fe887d0c3d226a7312b4701063d760dbb05ad8336c13ce09873ad97be061612766b0ffface0415fe17e90fffa1e043e4a0cef31d39cbab0f031fff04f082234c20a609733d3980dc175e50d736f6828bb67030ca56ec085b542caa0d55066a90fbc19b608db375e776063ffee58104f082234c20a609705d79435cb79a44c3341c796063ffe09e1044698414c12e0baf286b8db14b79a0cdb64c0d130cfd858981866d82f9c8985b1818452980ed6a022252f0c0c3294f5f9a181ba3f82c4d7d02675d049f6fa075d02f68104ea85a3cdd05ae81860c82a3cceba1e8efb40c28156d030c010bce971fc9936c680d340c590cdcfdc6818600a52042f020a417540a6a06131a098ef540dff6c19b608bb0b5d836ec15ce8280e940c365467221f6922a68f6a448d182818bc48263c13c2098906c48c374b07e0d712f6d83424480a08692f4d65206111a9500f240d38bc7b51a48185c487e4c2f060dc3068d82c6c3e361ef304f985fcc1b160c4b0b5582eac17361e5b042587b2c155609ab0b2d822adf602089504b2879942ca60b49070e9195416a21fa90b8685dc411e216b4fd80c200417121f93062a87f94102a5c2705a48594c147a0c910b768900416524a2705fa60c0617361f9b0f7982fcc1a360beb1ed48270cda7a178314106d4062f3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17590bec87d643d020d5d0f608c20c3e7a09ad21057bec63f260c535bd8824e4e44e2a18dbd8c200457e232b10f4085f643eb21ec106ae8d2543e79dbb18fc9822543fca08152e138a9042ca6349530cb85bb42e461f593e439022cc88e7306ded8c25e4f7ae0895054a87e4c3ffe55eb0bf29f8ec2ca634950f9185c4c19b209ad146182b354d01d9b184a185d8d9b4271d4d4d8c2e6c3f361ef305f98346c17d623d533e9786c63ffe098d047f706c63ffe0b136f588263413addeb18fffabac4131a089ed758c26343ffe177f047f87b5c3eee0a4f0f8f82d7c194a1fff0b6885a34140ac2510bf4ad2c41a0a0905051782ebd4e82178305a1a0c0456920dc3068d85c6c3de60bf304e5827ac2e963da904129801b696317890fffa9d058ea2513f06dfa8b44994e0cdb041d834ec15f61ffb04c382f9daa62169505ca85e5410aa2b4905cd85e6c3f36085b062d87bcc13e60bf30bf98202c3f1616cb068d824ac2f960beb056585e2c7b5268390fe4826a45482b3316be087ffd8da20baed998c7ffc19de0b0526018258dda820b4505d7834e41ab20d1506689e6fc3df21ed50fe882ee4145dd531840085e243ffe93d106779300c12c6fbd10412ab0c41b2aee312af6bbe04d07275173d1d87f24175e1e8106688345411821fd10f6a85d9410a1ee318fc98214c3ffe3da904f5837ac17d617eb0f79827cc17e617f30b65824ac12b60ccb0fcd87f2d9b420b050b2985d14168a0dd306c182dc416b21fd904e982624773a0be3470895f0358631f9358188f6a413d60deb05f585fac3de609f305f985fcc2e56092b04ad82e2c3f361fcb66d08594c160a68ced818c20043ffe67d32af6bbe04ea2e0d1b058d87c6cf4760baf0f79827cc2fe61e81046587b2c165608ab066085b041a7270bb4a887ef4610a61fff04f287b542eca1f65047282ce413a617b3328699ecb27a30a25436882794112a0a950f6aa47447b526a9f33e995bbc1a360b1b0f8d87bcc13e617f3070d82e6c2cb608ab0fc987ffd22a217e53f1d9527c175a165304d18357475566646c8e8c5e243ffe09eb05f587bcc17e61f8b0b6585cac1a360b8b066587e6c86fedb11051782ebc19ca1fc96368d2c743e7d86d1dd68bfd447b51bad18bc49aa7ccfa668390f8d87f242fe609a904558a90414ca82d1062a68b4618f60cdb265360b46171217890fc987ffdfea23da933e9bbe04d0720d1b058d87c6c3f921ef304f985fcc13520b9b0f2d82aac1356165b0b25833a59b420e290b298360cc436669f39a5828cc1a7a0d34ffa8c7e4c13d60deb05f587bcc13e60bf3052d8256c3f36cda10b2987ffcc4361f3ee3a8c7e4c3ffe1e730f2a82d5411e617732261b010487de560f0ff3937bc19b60dbf04ed87cfc11b6167b23a1833bd22a20a956ca88f6a413d60deb05f587bcc13e60bf3052d8256c3f36621b66d08594bb2a31f9333e99e4d41a360b1b0f79827cc1736165b344f645463f26e6511ed49aa7ccfa60d1b058d87c6c3de609f30bf982e6c1856165b04559a4ecc4367146f328c7e4c13d60deb05f587bcc13e60bf3041585cac14b6095b05c587e6cd276621b0b298250c2fca700ee128e9d04124a49055628b614411b6898175206b1463ffe16d50b2a8355419aa55b323d9831ec19b60ca758c0833bcb55e637eec28c7ffdbc22a84104fe8f6a43ffa09eb06f582fac3de609f305f987c2c15161f8b0b65834ac2e560cab0f558346c14b60dcb05c58332c3f3633914dc883414120a0a2f05d785e0d1e819b918fffa6c443caa0b55047985dcc898663b304f38379c17ce17e70ff382d6c3eb60cdb0b6d8276c3cf61efb050382f1c11ce17fb05838271c184e1ea705338301c158e0ca70b7d859ed76220885434887c158a220a2f634885e242f3a1fff06df85e356d220d930431820f43d6a172d0496829a43e39b6918bce87a4c10261f85052c820f38d231fff4f8861a461802179d0fc987ffc1986d49104bc82d0c2e7208c352408370c12720a2f05418360c14f208790b2987a4414b225450fa0820f478520d5906da87bf3a9230b890fc987ffc1a720baf7f88828bc2f0658bf3cdf8370c112a0b4904a19774c2f5220a10b2987c2418e208ed0426828cbfe231fff7788836fd3e234e2f0f9f7bc46180217890bce8284c1b2608630bc685fb4107a432f06ec87d05908277a6dd88c7ffd5621db11e58887e4b36231fff7188aac46b55e0ceee588c2d0c1b860d830b2982054b4fe0c54f188c5e743ffe0885508882ebd8a229511066d8329c44a6603b043187cfc107ae48176206544618f6098705f3be4438a2317832edf962fbf2231789042987ffc145e17650f6a82794162a0d15062a8274c3f920dd33d676844616860de505aca9204127232b0ef08cad243f360bf305f58f6a4c6fd8e118bb2828bbec231fff0412b88443ce60b7315a482bfc2eea0ca53f61b1f8530220cdb063d956cc3ffef011048282235af820baef108c5dd4a67e1fff0bf4bcf8415fe0ca563f0a6045e0220d050482828bc175e1783044682d0d4e820dc3068d87bcc13d63da93a8b660463c760d3b05ad8336c13cec980f808c300412620e316ff082d1ca45e16db0fa082eec3f820d88eff0d3edc860a1f27065382d6c19b61ebb0bc3831ec1b1209892b1b922e38fc30d5b046d87b6c16b60cdb04ed8791c11ce0be7055396bbbe7c31fff05898200ca5de0dbf23b891f4b87c3bae1061fb9b84131aaca107138349c164e0b5b066d85b6c1ab61f2706dd8351c1676f6e1040cb7b8416fe0d250401a0784111aa74150f08362413122b4504829d45c1b5da1e18f9291edc11dd81e1840cb7b85fb420b7eef70c2bccfd8643050baa824c49f6e0e30fb70c79cc16e60b7f06529fb0bcdc3098d56508389c16b60d5b39816eb862f12085374b082e943f4a0cc905a98287c111afce0e970df92c3d860d433bd592415a502aaa0fe70fb3843ce60b7351b087e7bd9c3936105898200c1a4a4fa70ff485dd54e82098d04f0ae3843e4a47b70f376e38791c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5704f0a6d23225317894c149614d3c520dc97f14c7bdd7c530a776f14c59b54f919e298429ba8a5ac5216d30feb878fc14da9c28eb14f98a5c8520b56f314fe8a41afe0c3f4314c29b587c1fa29ee14a8f25d2c2a7c9069f7a8a7c4520b570f1f834fc187e0b3f61f0b60a4813de229f214af0a43cfe0d7f7e14c59b587c1bc29ce14b70a6115a87c8ce14c5e754792a7c90bae82b743fd209e104c6bb3257b91e4298bc485f243fae16370b3682785a191d8298456b1f2330530b730bca8ad25a052080f049b88e2d6f91d0298bc4aff241b921ef7053b829b52f92b8c8dfe4fbf2416ae1e6d5be47bf262f120a6d5be485f243faea7c8dbe4e8f252792eca0cbe4c5984ea75e7c984b6a9f2613c2b8c8e3e4c2c95379187c98f3688e2c50120d253a9166f26a5ee0a931dd18b75397931fff0fbf833fc14fed0c9051f64f263cfe0d7f61f068f263ffe089f0f4f82e7dfbe1bdc9ab17b77274e829ac9056a824141a0a51370fd7824bc2f06a1c906ffb872413fa1ffd1ed485e4c13d60b230f798346c14b60dc3115882594146608ed065f78726104a7516d0e4c2c4c10060d2549649ad1c75520cdb068d82c6c2e360d270f79827cc17e60b9d06ce8232c13960bab05cd826ac2e96e8e0cd64d04f4162608030692a4b2419b6bcc93a8b87ebb25930cc306dd8351c1b4e0d894e648262379930d3b063d8a31339930e033ffb7b3262f8a94c9065287c95694216ef040191edb2993a7412482bf6841bfe08a57d5085bbb719308530fffb432415a616370bfb833fc131a081938fb743263ffee57147a482a942f2e085704db85c3c17de1f1f040c95cfd2212179ec7a4c7ffd36921e5d04ae820dc146e0bf706cf823fc1032573f488482ffb36931fff7ea4829742cba0dd70beb85bdc2d3e177f41a482dcc1032660ec1a4e442413fdfd498fffb1e243ce60b730b4a82e542f2a1f95042a8ad241736179b0fcd8216c18b61ef304f982fcc2fe6080b050587e2c1a9616cb0f558206c1a360dcb04958246c1be617cb05f582b2c2f16f6490fcb8315c1b6efdf1044f7d927ef12ac494e24b1924112ee1810567719261032a2491ed491cfd549209370ffbad28354938a49058b93f0b14930c010bc4a908418220ca54c08824c34493080106ea85f543cae0bdf044692bf33893080f040cbc22358930cd50baab7e259ae208016c248375417aa17d50fea8295c3cae0bb723677612618021789582483044142209374c08820c360930d055024aeb849f861ff6d024c200417120be10ff08eb64152ddf898400828641232769d056185ae46a71f7898fff87b5c13ae1f77047b8293d49e1c789fcf882814180217890fffa72242c820de10608828441c220bc9058b8225c3cae09d706c082104119216c95cc485f15ab120ca50f92824dc172e0803347b75627fb420937045282e5d768233915844a6a8373131fe90bba830c4c2661e3b049d834ec16760b5b0fad8336c2db60cbb0f9d85dec13f60e070fc385f1c3f4e0dbb06a38361c164e0d8904c482e741b3a8a8906b8a230498721ed515b3b2a243f0a0ac52f3a72a26ae46179cc544c5e741aea09750616822d41ae288c1261c834243f7a1ed5056287e1339131fff4ef8ad2243eee08f70527b93c369130c010bc4b94241a620cb10558827242e6e1fb70fa485dd41032a089040782bcde1130ca566b86c2263fd69b41040587fcc9209a089cf8482354500209e705ad87aedf4819f0986928200c111afda10544826ec1b763f810fad8336c103a17c704c38ca84c53ea9b1111a957b41a360b1b0f79827cc19160bcb0f2d8306daa121f93261c879dc3fda1ed506e9827942ca64de16cd887a0c1b326be0ea84c7c948f6e16b6f284ff7c41032e10968848200c1a4a769d06a585d2c3de60bf305cd85c6c111a24c2e884c2b3d22130af370c0784261002b3f106ea82f542faa1fd505db824041602a7f150c085f142da2273504468329417be5c052741a902558120aaf10ce8297c1b3a0b9d040e824341c1a0c5104a1838c43c760b5b0fdda70242cbe0cad18329ab3b38131789164a8214b58130b4305ac82f0c2e360bf3070585d2c2ec21638d204d320c17127143680482abc1686678305e182d24163609f30b3592a0c14bdd00990ce8297c1b3a0b9d2b01820743eda7211070682e6c12861ef31bce8242c3d560a6b0bc187bd495060a90d3f8c2bcc50025c0504f382d6c3c7635d5071882abc18a2088d27419abf367e3866151f882bcccc1e1ff6d1f8e8604cc1e0ca50ffb7f7c63d6e1f0f0ff7b0f833be31fff068b87e5c3dae08194af882bccce7e1e36caf8e8604111a65f70401832943c6df9f1840082e243ffe1ff9066a82b542eaab6f105f0820443f2e1ed71b1c824143d2e673f0f1b9fb0c19b632a10bc182d0c111a1f6d170b8370b6de30c010bc4a0bc43d920b81062087d2415920905068285dd48e1e1ebb04dd836ec16b61f5b066d830ec3fb60d3b04288c02305e31fff51b8ad3c4112e1f0f0527a33c4ec4a0acec678c2c4c10067bf6da78c7ffd89e209d77278c227d49e30b5f7b08713c61802178965b88304414220bc90f2b94cfc120a0d0504188265c2d2e0b3b4c0885e0c2db6093705938349410060d9d05ceb4b84103a1f6d0446a9d047552409746b08346c16361e990f79827cc598246d30b2d9a84c3eadcb718400b0f841baa0bd50bea87f543fde46ced1b8c20043ffe0c81054082c5c3d6e1f7733079d8943fedcd718bc487ffc139208f723878b764101de5718fff87c35f2e2098d047b7e5c783620a050fffaa5c4131a1f1ed4b8c7ffc2da2e1b104c685dfc3dae09d70fbb8293c113e0b5f057f82dcd53620d2553388200cc20a67d3314f85c6c17e6174b3b3a91edb4ce31fff7ed08200d4e824e83354f99f4cc53e61492af6bbe041a360b1b0b8d87c6c3de609f305f985fcc119609cb05e587bac1c361e5b04d585bac1836165b070585d2c2c9608ab0582ae1c57b620baedc38c20043f261fff05a199e2db762efb10b299bd3ce60e) (ReplayFast.packedGroup 5 0xd170b9b823dc3dee17f70407b2ba414da8f28e574c29dd2f92d0c8f974c7ffdb9d21f7f0f6b87ddc149e089f0baf829fdbe520a3eee74dda7599d21657056ba95a399d3179d72748377415ee1e3f77e4837fbc9d398e95c74a3ca50e520a6d4e546e3a76f920ddf6794663a62f6e0b7744346a3a63ffe90e90bdb82ddc3eee0af74434643a618021fff6fb482d041a2e17377334823dbbed3179d042987ffd96d20ddd0b6987b4c17ae094f0bae82b743efe08190f1f826353ad217c50692837fc14dab668e5b4ecda4109e0d5f66d46cda726d208254eb464da63e1a65f7041287ffd8cd2a6690527826343d1d9d698fffb55a58ad20a8f05278253dbc521e8eeab4c7ffc2cae1ed752b4c2f5de8d1c569ccb485edc103e0adf5334ac9a332d31fff68b4822b55352f0695334859b43eedd169f0b482bdd30d1e1698bce8214c3ffea669633487b4c2eba0add0fbf837fc10321e3f0652ad9a613c2d669ab1782235bb91e6698446a44a34cd30b136834719a730d2da69060c87c5df351da698fffac9a43f2e1f0f0ff78227c173eb868d934c7ffdf8d21ed7052782d7c2ebedf2923cb7f1a758d209d50b2b82a3c1bbeb868d634e31a598d3de29069f631a768d2f469ef148355b68d3a46905ef879b54f92085ed234e11a43d1eb868c234ee1a5f0d3baa905676e1a79e5208ad54d4661a63ffe0b370bdb87ddd10d3de29063b7c1a616260c776834c7ffd7f5209d504af82d7c11bede29042f6fea79f52dfa98fff85d7c15be95a9062f73ea7ef521e7f66d47dea63ffe97a97f14823db2f531fff43d4828fc1612409ec3d4c7ffdd75283a90fbf859b58551eba9d9d4bcea42f7e17ad61547cea64b16a7c8d9d4c7ffc3efe0cff044f836fc18daeda8c1d4f78a43ffe08030f9f952e4cfa5eda9dc6485985df01cda986bf830fc15ae0b770b8fb66a32b530957043b8377d7351c5a98ff7a18a43f3df9a98b47bef037353166d5f50766a63ffe17777e14829fb53531fff57548345c3e2e1f970b2b82b5c3dae0bd7061b8355c3c6e65f70579829b43e1ae180d754c30042f121fff4c54bef051e52daa905a08372411ee1ef70407aeaa614daa7c8ed54c7ffd1552175f056f8377d41518aa9842987ffd055216d30fbf837fc14dac2a98446a70a305531fff765482dfc15fe9ca98fcfabca3d95308530fffa12a419a60cff0579829b571920ca52862a1904b96584a98fffa02a50c52089f6f94662a63ffe0d310f5b82ddc3eee0af706fb831dc3fee0a6d304f682a62fbe0a6d5f50602a63ffe0a7f431482dfbbe531fff73e482bfd5e53238b5a5073ca77d42c3e0c794c7ffc147e0c5f0f1f830fc14ee0d3f519471ca63faeb528c394c7ffc2eee0d5f053f879fc1afe0b7f4314a2ca618be1e3f061f8263c1aae0a055194eeb84115a0c1f0502831dc2c7e0d57669482494bc65cd298f3682cfc16e6409eda94c30043ffe1e4104a083784162e085704eb85f5c146e16376494859b416adc9298502a44a43e1a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd1e9051f8200c12da0afefd8cf18643cda166d0b1f834fc46228b28e58cc7ffc120608df0f7f87dfc140ad1e90f1f829b4ec5d83198bce8214c3ffeda19688c8377417ba09030b6987b4c3fae1ef7046f87bfc2eba0add0fbf87fa43c7e098d04f082815a3d2eca10401abca4194ad668e88cf8464189ed218f08ce04654233168f0467b886302330c010fffbb8641682be29047b7b8663ffed6190baf87ffd979209e1051f758661802861904a0b78a416adc6198f6fac8630c33179d590c85f7598d1da198fff837841a2e1f170f6b82f5c186eb2198502b7063a4331e7f0502a8863c4330d4f7de0688663ffe16d70bbb829fc1afedc19fa0c8213c12be0d5f0b3f825fd9b51f4198400ae0642d020a8f0f2785d3c3d1ed1e90401be1a37033e81904efb78a4127de819e40c8595de8d1c819d80c8337dbc52163ed80cfffa43d6e1fef040fb47a4143e080362d47ffa610020b895af482a042e621f310bdb831dda3d2166d0ff4ae324a18a08031ed48236c3db61ff704f5837ac19b609db057983295c3021ef304f982f9c154ede411ca9820ac125609635a808209451861745055b87f64112a2894daf4f7ea5d3d285e9042faeb843cda2310c2f4ee7a42cdabae0dcf4e67a415e65c04ccf4fc7a4b809e9e9e8f4a47a417be0af378f4c7fa4194a5acee8f4e87a5fdd191e9869282dcd4cd1a1e98bc485f24112ec728ff74c30042f121fff547482dcc2f2a2b4905cd87bcc1a96f2e905a0834c41b92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x170f05278253c3e9eb218e14cc2e243ffef499069882524162e0b370fbb82bdc1beeb218fa4cc7ffdf132088f0bf785c7c3e3e0a9f6f148307bf13383194c4c87c5d423198998bc487ffd813217c90f2b8275c3faeb52905ab829b410060936e04cc7ffdbe3208f70b36829dbbe331fff658ca3c643f86b219047f63c663ffefb190bbf82d7c140a) (ReplayFast.packedGroup 0 0x3ffec299060c8225c2e6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 72, 77, 79, 90, 99, 113, 145, 153, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h65, h72, h77, h79, h90, h99, h113, h145, h153, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b36 b38 b39 b45 b49 b56 b72 b76 b84 b96 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fd83ffa0ffd03fe0dfec17f807fa1dfd06fe02fee19fc09fd00fe87bf03bf606fc1afd057e80bf073f7833f013f411fa00fc1f7d83df01df436fa0fec07edc37d817da03ed0ef606f6c0bd833da09ec01edf0f76077681bb435d815db01760e76833b409d811db803b07db41eda076c1b6d82db00db43ad81adbc16f80ada096d00b60f36c1cd80cda1a6d05360136e1c6c0c6d0236821b001b61fac0fad03d60dd6fc1758075a1dad06d602d6c3358035a037d0f560756e06ac1aad055680ab072b60cac1d7d0256822b002b787cb03cb40e5a1b2c0b2d80cb034b40a5a092c012dc3c581c5a062d0d160516c0458385a0c2c042df00160fe683f340f98379b05e601e6877341b980b9b867302734039a0ecc1acd835f02b340598399bc0998119a00cd0fa607a6c0e98069a1d4d02be06a6e097c054d04a68053079360e4c064d0d260526fe024c1c4d0626811302136004c1f8d07c681e306e3705c601c6876341b180b1b04c600c687a341d180d1bc3518151a028d0e460646c0918111a017d0f3e073ee067c1a7d053e809f071f60c7c047d043e003ef87ef03ef40f7a1bbc0bbd80ef076f4011a1f0c0f0dc0e18361a0b0d01860e86c1a180a1a090c010de1e0c0e0d0306868302836020c1c0d060681030203700060ffa83fd40fe837eb06de05fa80fd016f7e1df419bd06fa817d067d609f401f504de806f07bd7077a037a86bd415e805eb0e7a067a813d023d7803d07dd41eea07741b7582dd00dd43aea0d740575c02e83cea0e75033a0d3ac14e804ea1c740c75f023a043a801d43f681f6b03da0dda82ed43d781d7b80ed076d40d7a19b409b587ad03ad40d68356bc1568396a0cb5025a045ac01680e6a03350e9a069ae05340935009a838d018d61a3402350e1a021aff041a001a87f541fa80fab0dea05ea80f543ba81bab81750675413aa01d40ed581b506af415aa0abc1cd5e0cd404d5046a803507d560f5407550daa82d500d570eaa06aa825541ca80cab0d2a015e872f032f7c14a804aa1c55062a022ac10a83f2a0f9503ca0dcae0b9403950eca83650165604bc08bd0d4a054af014a064a812541128162b018a0e8a8345402283c2b838501854342a0a1402158705030540828017bf0ff207f281f9417c807cb0ef206f28179433c813cb807907b941dca06e41ae582b900b9439ca0ce404e5e08e400e50fb283d907cf60f3c07650db282d900d970eb2039e8159402c83ccb07320332869902997c04c838ca0c6504320032c1f48367a07a50dd205d2e0b3c03a50ed2836900cf609a401a50f520752f03520d5282a940548394b06520252874f41148014b87c9034f40a7a093c0f2581c9004f43c78164bf80c9074941a4a0e3c0525818f02494024a1a3c1e25c1c480c4a1a2505120112c3848184a042504120012f0fe207e281f143788178b01e20ee2828f41b880b8b867102714047a01c40ec581b106b141588398be0cc400c50fa283d1070f607441b4505a2830f00d170ea206a2815141288028b0f220722819106917829100914388a0c4404458211001143f0a0b840385c3b081b0a058504c200c2c3d081d0a06841a85f82a100a14390a0c8404858221002143e0a0f040705c1608087a1d0504820082c3c08107a0e04003de1fdc0fdd03ee8181068160a0402050e028301010170dee0402800143ff017bb03fc0dfc82fe00fe7c3bf007ba19f904fc00fcc3df01df206f90d7c057ce02f81cf9027c823e003e61f780f7903bc0dbcf05bc01bc815e412f002f30eee06ee817743cf01cf3829e009e438f20c780479821e001e433b813bbfe1fb80fb903dc86ee02ee603b81db906dc816e066e704dc00dc87ae41d7003bb0f6e035c86ae415703973c1970097208b9005c0f9cc1db80e721b39059c019ce1d380d39029c824e004e61e380e39031c0d1cf81b7028e404721c380c39810e020e400721fd80fd9c0fb037b20bd901ec0d6ec1bb00bb20adc09d9e01d80ed9036c86b602b6602d81cd9066c8136003670fac07ac81d6436b016b301ac0eac835601567e095801590f2c8196069660a580259062c8216001670fcc07cc86e641730073302cc016e8666413300333c3d3039ba0cdd074c026ec11b801ba06990d4c054ce02981c99064c8126022661f180f19038c0d8cf82c600c643a320d1809198046078641c3206181a19c143004321c19060c020cc103000320fe807e9e1de81f5d0cf4827a007a61ee80ee9037486ba03d7705740174873a409d011d30fb40db482da01d77f01b40eb4835a40ad034d305340134871a418d008d3821a001a43f520fa807a986ea06d74175203a80da9e05a819a904d4806a07aa60ea806a90d5482aa00aa70e5405ae812a406b83abb005406ae87ca03ca7c0e5036520b2901940094c3c501c52062905140114e1c28055d0214820a000a61fc80fc903e40de4f04ae01e4877241b900b930ce404e4805743d901d9381b206b24159202c81cc983320132411900193f0fa407a481d243690169301a40ea4835243cb812938052039743c920e480649869201974149034bbc04903892044904240024c14b83f120f8903c405c4e03881d8902c48262006261e880e8903440d44f82a200a2439120c8804898222002243e120f080709c3610161203090e840684c0a1002121e080e09e06081a0905048082009760c081c5d062e800207fc707f8022e82fc410b807e30ef806f8817c067c7f801707e740de21af00af180bc073c419e20f9c079dc09e011e21b9d007805cec3ee0073a1d9d03b80db8f05b80eb8835c40ae01b3b04b802ce805c43ce0333b8267039c40ce21a700a71809c071c408e010e3e00701fb107d881ec02ec603b01db106d8816c066c704d800d8806743d600d630d58055880ac032c7812c002c43e620f30073186cc02cc406621d301e9dc1a600a62093100980f18c1c600c620e9c1a31f828c070c41862069c1a9d820c01f4437a20bd003d1c3ba01ba205d10f680768c05a039a20cd004d1e08d000d10fa883d401d461b500b5101a887540354702a804a8805440ca034a301280e28811402147c00a03f220f9103c805c8c07203b22059104c8054ee0190029d0d4882a400a461c900c9104480048f0f8807888727419380e2301880e88834440a2012238044078440c220a10021187040304408201023f8127000443fc207e01be180f8077841dc206e0089dc01383e3a1ae1078e038ec3638163a02e1018e0e8ef0e7006708347409c006c3028e06b0824740ac012c3805807984023a1a600c6187e8078741f400f43e1ba00e1d05d08187076860da005a10cd08268006870f50075081a843540154301500d0e82280028787c803c840e421b200b218748034840a421e200e21c0c4034420a2101100e10c1840084208200021f87f001f0437820bc01dc1828701704338209c001c1c3d801d8206c101600260c01803e820f400741e1b400b4106a08250005061e400e410d20829000907010e0e20831040880108300200fc0870706e07c170007020d8102c004c0c183803021e8107400340e1a800a810140872001206088000810f800780f05800180874041a000a0304800080878041c000c03868002804083a081c1c0180070100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc49114c5bc43d4623c90469829ac1cc609251f40832ac15561ed306e985ccc3d160af106c48359247930d330f5582bc410621fd10f414e7263d460de304f182bf411560ad30fc5837524d9308011c108260255930cad055685ab43d5a09ad1c848a64475220cf10578832c4100216f104c087d8411c209f11ae88c5242e060b031668824c414d608d307194c5263d460b2305d587eac11a61ed30535832ac1cc60d3d18244f12619d609eb0575837ac13f60c4716c04c12610fa177c9024c2c8c6ba2293097c4c32ac3da61e73070c4ee2615a60daa95c4c374c12e60e1891c4c2c8c183a17ab0569834aa4b131fff0453821d42f4d318986f685cf471e13e898b788ad4414113689856987e2a4d13087d0fac4ea2610fa31d09544c38cc175639d105914f2266912307118e84d2263d461fbd1da08a22644420e629844c2bcc3f963b41066c4bc2611a61f2a9b84c2eac18d608d30be9832cc116632089e84c5bc43d461785042287d62721308010b7882a0419a20ad104048295c16ae36b09d04cfe444ca23209942882bc244130d230bce82eac11a60b2a9204c2c0c16463ae105ba4c02618022b2106f5827ac2e820e110fa885c6c19360aeb05f587e1c2ff6232092f8c7bac3d3539f184f585d0253e308d305394c7c63fda0e1890f8c234c1a653ef18539838625de308a10fac4dbc6124a1fbd0bbe87cac155608d306e9832cc3d16285106b24e3c61646091905d5883c611a60d729fb8c340c1cc52f719a5087c6a6ee31f310fb849dc63d460cb30f598234c2fa61f2b05d5835ac2efa0b2314b8c7ef417c60e6290b8c7cc414113e7186f5827aa5ce30b59050c4d9c613320cc49338c5bc41c4a0aa5050482e2410253c7185de8c1c4175608d30579823a411b130718f518348c16460d9d06218236415e616f3046982b4c4e62166b1cc84d6c63d461f530b698234c3da60bab1398879ac5b2136b19728823c24d6338b10b4e8348c17560c6b046985f4c196608b318584e2c67f2226511858ca14419e120b187318310c15252f3184c085cc4141127318f9582eac2efa169d069148cc63d463e310bbe85a74137a0d231498c398c175621318469829aa7c631ea30f95832ac11a61ed3053587eac1cc60c4306914b0c62e920cd89a18c2604116217d105044a0c63d461f530b698234c3da61f2b05d5879ac2efa33d1869187c4c1cc53dd1873185f4c1ad535d1849287ef463a139d1858185c0c126131d1866c82bcc2de608d3056987cac1756082b0bbe88b4616463cd186f6879b259a31ea306f68380c61a20e629468c34442d1130d1849287ef42efa0cd90f9589d4611a60af29da8c2b4c19952b518f51832cc2d661eb3046987b4c2fa61f2b05d5830ac1ad620909f28c2a6412312e5194c882ef44ca31ea3069985ccc116608d30f6985f4c14d60cab06358f64250a316f10fe482f2414113f918f51832cc3d6608d30be987cac17560d6b1ec8c5df45b230d2305918310c732309e307314a6461a6635e104598ac442fa60ded063582c8a75231ea30fa985b4c17a608d30f6985f4c3e560bab0f35838ac41230b230f36837b41c06177d1d88c7ef41cc52b118f51834cc2e6608b3046987b4c2fa61fcb0535832ac18d61e6d0bbe82c8c3f7a3a1187018398a542316f1069982eac19e20b230fe482c0c14121e6d0b59880463da60c2a9ff0c2b74173d2fe1846987d4c130127e184818204a77c308010b69879cc798209809ef0c7ba418092de18fe5879b26bc31e6d12f0c234c3f9539e184928398a53c3177d18f0ce1843f5521e1848182c8a7dc308ad0b6a8287450c126e19170829ca75c33ce10bd54ab8611a60baa9970c2eac45c308d307054f38615a60b4a9670c2af4162534e18f69879cc143138e1864d8a68417d61f4d0bfd87cb25ec30ac904a84dd863d42175093b0c268c1b361f9b057587fac167609fb0723820543e5a172d0fa68928242c31ef104e48e284102a1f4d045d87cb43fd61ffa9130cda043cd93c6185d28386258c30e19057e891863ce638618f69832aa50c31ed5071a4c1863de209a30bcd85cec17f60c47159085a242e5a09c90416820541a2616e292d0c7cb459821f5a94d0c7bc41346171b064d82bac17d60d9b0fc385fec2d1216e3041685cb2594308a50b714d2863dd6167a9250c2e4c2dc538a18f788268c105a09c90b71820543f0e0aeb059d4ec86105a16e29590c2fec188e2321960087cb27a4308ad060382e1c2dda08a30fce85a8a624316f106b287d2416e12e218f518fa044e820afc9d10cb3042cf52a21856985bcc3eb1222186158f0863da61e6a9610c7e1c68430aeb04fd49086124a0a929c10c7a8c3ea637c119a0480863d460cb31f208df0611a60bdd0bee8e402578308ad050e82c742d453dc1849287d625b833e81067e883041b4a166b04b582b4c1ba616f30bb98aa024d83166b1f408d302558308011a0085bc245831ed30b694f3063ed20a189660c7bac1bf534c18f51883042fba3b4118c08398a41831ea30fbe833f417ba274186298398a76831ea30bee8810266831ea30fa985b4c17a608d30f6985f4c3e561e6b07158d1027c831ea3065985acc3d6608d30f6985f4c3e560c2b06b58d1067d020e6306298c60419fa204185de879b27f0316f10fff82ebc141127818f78838a41a52168899c0c5bc46b021ea29ec0c21f419f92d81960085cb26b030c630504496062de21ea304048398a63030c53069e82bf27d0308530fde833f26d030b3d057e49a0611a608ca9d40c2b4c11552a81848c87d626503169104c048a0615d60d9a9e40c79b413023481871585f4c17a53881859e87df251030c471600882061136179b05fd8dc063ea217510f7885cb43e5a1ec904a485a225a030c4b046985e2a4a030aeb06754e4063e561f7c9480c221415ba0e189080c2d141c0a0d649700c7f642eb13601849287ef415b13a01845e87d14173132018b44826442e813c01841c85a625803300104d14d00613020a090b6987b4c2d65300184a982d4c2dc5) (ReplayFast.packedGroup 6 0xa08981ac21f4109d20358619828cc11a617d3053585aac49a92bd5843a823ba67ab08d3065948f5645821e6a9eeacbc2419652dd584568268c3d860dc30b7185bb4188e0deb06034bb561a62171105a449b561c5a0a7507064ab561336083b0bfc87fe417860c709a6ac33743cd924d5932a82bf271ab09a3159087cb41bd609fb1e9082bac1b061f870b714ad563f1a0a3699aac2bac197523558600822b42d520da90fdc495563de209a30b4487b24105a09510b7187d343e2126558f518214c4e812a558535879ac11a61ed305398ef843f520e189c2ac234c3ed528559eca823ba60ab173104c0481563de2168905cd87bac1a3617909dcac20c415e12b9586e987cca672b0ab105188ab027b2b1f8d10ca4b65618fa09d89acac5a24172217509ccac9d94193529958fa88bdc4146921959440823541bd61fba9b4ac298410c238e91ad882602652b0b3b0f9d822ec15d60beb0ff58366c19361ffb1b80482563de20e0905c885d44193629a105f58e452662b17cd0b7148c56134616a305518284c3d2616e29c8ac7cec3d8a0814988ac7eac1a4521158f518214c14a61fa50732822fc16de173f0fc78398c197a0a6b05cc8234c3ee52815860087bc419d60d9b17f2c5d041822168893f2c2c0c3cd93be5866685b8a57cb174b0f698212a47cb16f10f51821147802170e92f2c226c73cb179104a84a7962de208290be4828227dcb3ce504004bb9610021ea3057987f2c3cda3b41041e8f3965de20cd89672c7a8c17ba17dd0bbe4e3961aea16949472c2c0c11e930e587348386241cb1ed30f394fd9611a62f65869982bc26ecb268105d549d9617d617fa9db2c233471c12b6584698cd9614e60a1891b2c38442e813d65840085bc43d462d2504d285e946e4a2ea5064085d843ec208e10433828045f4a24650656837b41a7a20489232c7a8c611208d305d582c8c13c63c8897d2cc694611208d30439829cc3ee61f2b05d5836642efa0b231a448340c5ad131a586568ea22434b1f2d1f52cb0842dc52ea59428832cc3d6608d30be987cac17560d6b059187a8c60920bdd04f18398c136a3e809f92c5cb43f9a16889b92c200411520ca905638a14410fa2a2105594b49610022125070082c04135a17ad1f5c484963d463cc514e28df14618a17dd041e82ab41b5a177d1e7c87cac195608d30f6985ccc19e20af10be88b9e26f8b08010b7887d8411c2086705008340455923eb905de8a78460e129c5840085bc43d460bdd186287d8411c20a0106808ab2478e23eb89e62c2004142a09010b8087ab4175a27e89862c20045ca20cf10578881142fa22ac91e7c82ef46b620981065082a843e42220906218e1144c8a08d305798891411b126458f5182eac164609e311e4489163d460d73053582464488b08bd07314e1162efa0cab0f698ef82408b08010f518d014590a3a85110c8dbc41cc63c7907018c0643d820dc11cbc835cc3f9609191da08ba161732177d1342cea0411e53a859dbc85bc2550b34890f3685df45e121fca9642c7a8c63122b050bf182a647ca20d73046987c2c17560cc50b5c82c8a560b16f10f51888645ff208d30659835cc15e61fcb0fb58282412321e6d1da0838942e9208c9045e82b641cc60d9d05494d0166ef223f9110c8bfe411a62e79069e8b3e25ff31ea3064582eac1aca0b2304928e64247f308010f5185f8c59f208d30f5582eac164616b906f687a0c69120a311e7c8d6c460e21f2104c04f3e64f7238e8967cc5bc43d460cb305358b9e414120e63065685d246ba137798b788ade476f3277110b84ade63d4622191b788398c78f20e03173c8e5e611a60c8b1398835941c4a3e88973cc5bc419660af30fe58282476820e2516184f1e616460bab0bd587eac11a60ad30f69832cc2ed6168b1338835924f7308010f5182c042e0231b905ee85f742efa0cab0f6985ccc437131b99728886e619620cf09f5cc200463b20a151a5c8e3a411520ca904fb8e96452b23e389a5cc20042de21ea3044087d8411c2086704f8879b45ca235d10fe5830ac15e208d30f69838cc17561e6b05918398c1aea34e89f1cc20043d4638e90f94822a4195209f71d2c8b564124a3d591fec82c8c13c60e63109888f227fb31ea305d58234c14d63bd98f9e8398a57b31ea3059182eac2f5608d30569829ac2ed6081307314c766100227e90f94822a419520ac704fb8e96452b22d5904928936411a63ef0926cc5bc43d460a6b07318cd64164617ab1b8482b4c1712176b16344cd663d4609e31eaccbe2460912d5986b28322c11a60af313444a5662de21ea3055283624118a0af11e4c834ca74b316f11bcc82c8c17560c6b046985f4c19660af304598282419e20e250ba485d626f3316f10f518da6415e20d330b998234c3da60cb30579829ac2d160a09071287d6452e20d649b4cc7a8c60322119055285ae471323c99846982bcc14d63b110fac4e2662de21ea3069987c2c3e560cf106628a4641cc6166b06b582b4c2fa616f30f5985d642e920a08948cc7ef4197a177c908cc7a8c44320e63049287ef41aca1f5913a88322a443316f10535835ac11a617d3064587acc5cd130198f518240c17c60d031ab4824c24fd308010b7887a8c49d20c810fb08238410ce09f10f368b9446ba21fcb061582bc411a61ed3071982eac3cd60b2307318240c69d30d030498493a656d238e9840087a8c13021f531d488234c17ba17dd0f9585df256d30801048a85fbc136a346896b4c25a41c3135698b78838cc126608d30569832cc15162e698504838941ac926699f2887a4419b12a698f5187f8c168a0b7504984b1a63e7a08129a34c7a8c53520b2305d587eac10d608d30f698374c14d6168b0655825cc15fa0cfd1f408398c2fc639a9973883592535316f10f518e724445224a90469834cc3e560cf11f408398c1ad617d30f59885c2495316f10f51832cc15e60a6b05048398c1c4a1fbd1f40822ac19560aab056987b4c1ba6088b0b99879cc3d160cf10578835942e9216b9066c838641132)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb11fe823cc1116168b0f368368c144a0d6506f68d9c2420708011e018348c1756086b04698374c3ea60973137e4f00e10021ea3067c8390c11f223fd0469834cc19160cf106b28298417c6098111ea8398a47fb1ea30fe5829ac597935fd84008219c59ca1f2b06558234c3da61f530f3989bf613020a6114804abf63d46277d07318390c1a460bab0fd58234c3da61fcb0655879b43d3a377d84da833f24efb0a6b0f358234c3da60bab061582c8c767a0d2292beca1741872081912308b39242fb34bd07314f9f6164629bd06914d9f618720818933ec7c4c18863cd10bbe4c9f63d4609e307018bfb42ef9347d8f51824e413e60bf3046987b4c19160bab0b59879ac16460d231428882743d460be306bc830e41ac939bd86c687c7a537b0d03104e4c6f65ada1fcd1e244faf641023e711a6e4daf63d4616b30f5987b4c2fa60c2b06b58b2f674221e6c9a5ec2c8c1a4617030621879b2617b08d30569894f410160d45139ec7f443d713b3d8b818350c3cd9333d8400822a413ee285c969ec33341625353d87218348a4a7b16f106598382c7079313d84d185cec188e385d040a4d8f63d460cb30f598234c2fa61f2b05d5835ac67a20cfc921ecc1743d45383d955682822507b0d2318f0833f2407b0dd90f6c8297418f937dd8f7889d842d121f2510b08fbb247bb39dd06004f7763d460af305358b0724bbb0cbd1b6e4e7762ea21f5106c888d9243bb0a6b1f6ecbc2419f92edd9e0e829aa6dbb0afd134287a6275bb16f105d58dc2411a61fd117264b3763ce608189a6ec30042ea220ed06c885d0261bb1f2505c88205475da17509baec7c0c1c62291c9daec7a8c19661eb3046985f4c17560d6b05918348c12060a430731485763d463a6d040c829cc2ce608d3056982bcc14d608f31a0e8398c3e8a22ac9c2ec37142dc5285d861c8de7260bb1f2b05d582bf413c60b229bcec26d45339279d86238ef9456412b9d8f78833ac13d60aeb06f582cec5642399d86a482052533b081918cec7a8c14e61e7304b98234c3da60dd30535832ac10d60cfd057e82c8c1a461f131cc84a27618b60b48984ecf3b414d5209d87218398a7e3b08f31d4082bf26e3b1ef104d183524178a331d998a82cb2463b0deb0bcd4f4763de2089b0bcd8d6524a3b0b910b444e47615a61672948ec2c8c177217ab1f0ec2b4c10152e1d8f9e82bf26c3b0c010f7885d443ea20d9105c88bf92783b08d30ff94b0761cc6341d8fde8f702483b0c9b13b287cb2503b0cab1df687b4c1486311497f6c5a743cd937ed873189fb644421e6c9df6c7a8c3e560cab046987b4c14d61fab10f08398a73db1f2b13a88236263db0b0505a18348a7ddb172d040a87fec3fd608ba9d76c7cec17d60c9a9976cb3b42dd922ed8b6485cb279db29f1040c4b3b6115a08d5042e85b5271db1f6904748e3a261db1f1d0b5e483b614221f509fb6c7bc419d609eb0575837ac2e36179b0fa8824442d112d6d8f788268c13d63c4906f585f342f360c4715908ef942d11266d9b4a8200274db0e390b5b4a9b61c720dc69936c38e417cd226d840085bc415a216d1052b82d5c50db368d057c4c1b61c72170e9036c5bc43d460b8505b78294c1ac93bad840087e8418c2098091d6c978445693dad941a826025b5b0cbd06cc4d6b63d3a1e6c92d6c2eec3f76087b0575837ac17d608070fc382fec2f0e24749556c7cc4184a0af89156c22f43d313cad8f3589952595b265506b24d2b6409a398c9256c200418020b5d115a87f2c1c5608d30be9834cc17a609810fa085d04649a0b0d0fc682e3419e216b1044f4c4b63ea616d305e98234c3da617d3053987cac3cd60e2b070c89954685b1e6d05f682bf2705b1f530b6982f4c11a61ed30be987cac3cd60e2b132a88982679b0b3b0b9d822ec15d60deb0ff58201c3f0e0b870ffd891d27d9b0c33101a8234c167a2de09d66c286448c21f7c9966c22b42fd6324d0ff587b742dba0a070b764a3363de22355062487d427e9b0d5917a6c21a43d31374d8f518398c117a1e990bbe821a47a9b0dbd0f364b536197a354d84da82bf24a9b0ad304854e53610021f531e868348413013e4d98268d9325c9b0cb305044d9363d4609fd05fe85be2549b23150b964c93619d609eb1e2482bac1bd60987062388c545641304d95b28382a409b0801067482ba413021f5305e98234c2fa60a73071588ad47ae9358d851c838e41a1d398d84008dbd4456a2d7490c6c20041302250d06694da361c16090b046982b4c14e6082b115a82862591b0801065887cc413022ac10fa987f2454e93f0d8fa985b4c11a61ed3069985acc6161330d850c8a7c47a1b09f30705824e415f1250d856985bcc4d11290d851c8375a621b16890be68ef927c1b300d147a4b83611a61eca9b06c7a8c3ea616d3046987b4c19161f2b0b59879ac50a226551bda4a03618aa0ad49806c20042de20881064087d8411c2086704b388ad41472082b0be382b4c2ed208250b7985d6263eb0bd304c0487d6147208ce9f7ac28e42e9d2ef5851c8293a6deb08010415828ac1c560ad306e985f4c121617f305e9885d271eb33b504004a3d6100216f10fb082384147217c70bb48209414322e0113a8829ca7aeb2bb5070c4b5d614320a73046987d4c13e60e0b10bac260412720cb1057c4d9d61c7209d6933ac7f2c796a2a758469820c45ec9227585788f1d6572a0972963ac370c7bc134758b8c8296248eb08ad0fc687cb42e5a23151fdac5b743dba16ec9bdac35942efa1f451d884aed610d21e6c99dac7d4c5dca09809edac32cc2d6608d30f69829cc2da631b5850c886d6100208e91e608dad63cda30e504c04ead619e20af104588ce52456b1f5d1a6a4f2d62de21fcb06158234c3da60d330b598d0d2416b0801043082984130226c905e98acd63eba0cdd119ac5f4c7a6b0e2b0f364b4d63d461fcb06158234c3da61f2b0f358fa04488a2e209b1ac7ea413012635840a82cec3e760aeb05f58a05419361f509a1ac282450a208b106784a0d61922) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2d0b968364c2d9a23dd0f54826a413b1355b86008268c3dc63f6b1ef58f3cc3e5a0a4d06898c3cc14260ccd040a8366c3f8a0b25057582ce41836171b0fa8827843e221f410be0820843f820a7912cd8d66c2d1e2c2b05874d66e1072299a92cdc2d742daa3fe094cdc7a8c68360945114d8294c6e360bfd045b8397c2f52375c914dc2dbc2e7e1f670bd4826d4197a211512ee82bf41a3220f10f954dc6e14a6391b059785fbc19de1f030bd4832f45d0a17bd15ec4e46e423616af062f8edca42371f03059185eac3f560ad30f69823cc19562ce51db985ea447c9341b8400838bc185e16cf06978305c139e082705eb8294c695a0cbd04308a0c413013deb8600822b42d520da9063b879dc17ee0c0f0f5b8243c10720a53056e826d4197a290b057e82c8c3e560a0304698c6cc2f6e1ec5043c4fdae3de21f4d0f96827ec2ff60aeb05f58366c193617510fa882e4451a1396b8600822b413462a4b1ba5837142d5209a906d48c32c10f20c1305098968410b1346b8600822b42cfa08e504a98b004108e3ff31bd5c7bac3d5209a9047682b6c190e2d949ed5c30043de208ad04d18ca5441162c2b191588cac12c6374b06e285aa413521f8105b6823b41aee30dd040a82c946b1630ab84d187cb42e5a1f4d050982e5411462195060687f0a46570c0104568268c2dc608a5040a8271453421f511a6e85e643d520b6d198587e0c1145322b8f5b82a3c79e624749615c7bc4134630cb04478263c3f1e0b8f0f5b82a3c14a61f031e7987cb42e5a31cb0b7182294105a081506a48a72e7816168898e5c300461e61f4d06668366c15d609b5060d85c6c3ea21f11041085b5416ba0b23061c8a42a61972a4b06e28dd2c46960d769ba5cf3cc69ba1f2d0b8d88a0461e5234b8600822b42cfa1f8105b6823b42f0609dd0b6a82e543e9a2ce10f968b304128d2a4b84568268c2cfa16e31b4582294102a09c514d085d443ea234dd10768364416220b6d0476835dc172a09dd05aa833526b1709fb06fd82bac3dd60d9b0fad85a2412221f989b45c7bc4134616e3045285f34102a172d04e2827ec53420aeb0ba88366c4a39208b8fc38391c15d61feb0b8d827ec3f3637009985c268c114a16930f49827642e5a3421066d4a42e17561fab046987b4c3f960cab1305c2bf419fa0b3d1ea64c82e3f1a0d5e9105c5ac41bf13c0b86cd85f1415d60e3a9205cd2f4701708dd0bae879b2601731e306734802e737a179e9ff9c7e1c188e0e470575837ac3fd6171b04f587e6c6c392df39db98340c16461fab0f69832ac3e7a354c9f79c5ac43ee12ef38f6985acc50a126f384008dc2419e23add06188c15279e709fb0bfd82bac17d60d9b064d8d87261e71ef104d1833341a2630dd0b4449dce178a2d3c9db9c7a8c70e629730b8182c8c175608d305358e5ce2f7a0e6294b9c7a8c44e60e630535879ac11a61ed305d5830ac5fda0d229139c7a8c137a1f130f368b2cc1a45387392d98c6cc11a637b29039c234c1ae609191eee4dece3e56377c93d9c99b47ac93bb387268204a57671ea30579829ac1cc61fbd0492833624b671fab0f69832ac6ef931b38f5187f2c14d6217c9759c20042de20cd10b68836e255670c9b0ba84cace1492241d0fa84f2ce18860e629659cab843f9534b38b7887a8c3ffe178506f885fc41852206c9799c22cc4ca217d30b4e831ac1a4533338f51834cc2e6608b3046987b4c2fa61fcb0655831ac4cfa0d229719c20043d46257d1d09828541a2a0b270b8b85fbc12021ead1ee98299450a20cb30f598234c2fa60bab06b58348c1c86382291e9c89d41c313dd3861c8a94c16460bab0bd587eac10d60c6b046982b4c3da60dd30be9832cc1c160a6b049982d2c2d160973045987a8c52022d530731828941c860d6519a9823d419dd33538b3887be41172347c96a9c5bc45ca60d65061287de414121f710418833ba5ca716f104628282454d237709529c5bc43d4626131a3e88a4c5d260d23047c833e46b260e6305358234c1a661f0b064587cac3ee20d6506c48b534198935938f518278c17c60d650f458374c1556354c9749c7a8c175608d305358398c12060cee9149c5bc43d460da305128390c1a460bab0bd587eac10d608d3056987b4c1ba60cb3070582d2c1356168b04b987be43d060d65148087cc42ce217750fc4828224c271f0306774e84e7a460b2305d585eac3f56086b06358234c15a61ed306e985f4c3ea609f3070587f2c14d608f304058222c2d160cab04b9822cc6dc60c3916724c78e100216f1066882b443ee136e38f3c8b68c15d21e6d0f76830e4100216f10f518a40419d217690bd08298413021761047085b1c2e4e09f10be38229c4b1227a31fd18368c144a246306b28d18c1b8e0cc50b9c8261418760a3b0575837ac19d6089b1a6e4d18e2e7a09989231c5e941ae21e710bdc824e43df13fa38f518398c136a318093d1c22b43d460b43072187a9c7e460e6296d1c20042de208ad0f518334415a216d10f7387c5c11e21f710bd0826943df20ae905a18390c3cda0a9706cb8398c3dda08751f91c36341a7a208111c4837ac3e2a1fbb06038cbb27a4708010b7887a8c187231c3066882b442da20a5705748cf0c3ee209a513e18234c3e560bab06918390c604638238731826d4487930238f3587b4c18561e6d06f68d5324f870e0b11fe8390c3df133c38699822cc11a617d311fe831ac6a7939c38bd2835c43d7131c3867485da415d235fd15618340c2e062afc9561c20042de22d8304d285e943f920bc911a18234c14e6290105308ab042ec208e10b6385c9c7c8617c691a1c27cc1c1623fd049c8390c1a461ef90435879c457113e438f788268c14e61f7305d58a4042d3231ed0bd08371c3d4e08a712c4836347d7a171b064d82bac17d60d9b0fc385fec6707172d0f968f60e3f9a310c96c1c20042de21ea3108185d8411c20a0104f88c20c1a460cf90721823e447fa08d306998322c3ee20d65154482f8c6fd930838f5182eac2f561fab046982b4c3da6) (ReplayFast.packedGroup 6 0xb2304a189f92521f16f10fb8820c41c620939132a82824741f1ea315568309415d20be90f7c835943cda1f43073182f8c2fc631810bbe830742e6a0b350b3a82fd267ef08010b788234419a20ad10b6887b443e8e1ee70f8b8295c60160d33059987ccc11a60ad306e98382c11961fcb05a5825cc7cee17a1054b821d462ee1fe7051c8aa1c2e5a1f2d0f66829342fea1f750bba8230c2fda1e6c98bbc20942ed23ba69f3bc8f4c14320ae90f368e9de3fda081d047a4c9de1002086105308260258ef31570f9e8a29a48ef08010715899d42fa6086105308c7d25f6f16ed04c185b8a4f6f16f1065782a5c114e0a0891dbc2f3c1c623ef296dbce6dc3e1a2ab70f8f4e6de556e089e94dbc397c3e1a0cde90dbccb845f4d3eb7935b838dc111a179e935bc5c34191a0936955bc21d4652932b7856e822fa456f0add058f4f2de11d2179c965bc2aac19f934b79a70832aa496f0afd067e87cf46e2d30b78fd987a2c69653f379d1b820525e6f0cc104c04dcde14862888939bc348416420df8959bceb9c6dcd33378f9e89c5a466f170d140e4f4de1a8a2356969bc268c2d9a331c929bc20041c2a0d150b7785c34168631ed1bb287fd24c6f3e1d0b394e8de742e09a2951bc7c94768e081505968b0de542e09a29a1bc7a8c1cc60a6b18638234c3e5628c69febca42c63d92fd7852b8305c5d662edd12c04af5e3d963cc704e548f5e3d460e631a44887726baf1ea30f7e827f41c4529d7840087a8c1c2a0915059785fbc143e39730f9a4ab5e10ea0a96996bc5bc43d460a090fc282cbc3f5e16cf1dab87ae261af098315e082c4a7eaf09cd168b4bd5e2f7a0a929babc232c11a60d4a9dabc200414d20c691e4048d5e2de20905040c829cc11a60cb307058a79a62af1ea30b698849c7a4d2e5791cb87f526caf16d90b8c4995e3ffe0b3d057e822ac15a632c70fc582f2c16460835058185d3260af1ef10456859f4199a09491ecb8c3b43f312b97857e85f54472f368904554f65e3de209a30666825242dc60c59045285c62432f1f030b574fa5e3d461fcb053587dac41621e6c954bc340c2e062716914bc5bc43d463717067e87cac11a60cb3053587dac1412331707314dc5e7d8e1ea2938bcf09c4dcd3b1785098228a562f0b95046a4cc5e1a4a231786e682a4a7a2f08831dd94b45e19fa0a931c2a87caa722f0a09061288402622f09a30b9d82fec188e0815125082cb2742f0b9305164a85e1a2616cc990bc22b419d617eb057587fac130e0a071fda82a8a602f1f430ba18af9a7fcf087514404bf9e170e23670b6e82a8a77cf0825056c4af9e3d461e6d1af387f2c3e263edc9af3c79b419863b8904154a79e714e0af898f3c20042de20ad10b688cb9a6dcf32c7069149b9e474e1ea29d73c250c148634a69973ca59c19fa1f2b06558234c3da60e0b0fe585ccc3cda3b6713b34bd9e10ea0deb104049d9e15d22fa69db3c367419ce2ba71dd348d9e115a0c0705c385bb415460e1d04514a59e6cce0afd0f958234c3f963d4c9b33c5ef444ce1e6b0f69830ac7a9922679dec87a8a78cf1e6d0fe5830ac11a61ed30f95879ac40cf2b27057e4fe9e78ea08f097d3c2fe42d4a09f893d3c230c3fe93ba7868282be2574f16a504d28c02a474f34a706d18b09a5b4f34a719638d4f24b4f0ded196382c8a534f0afd0f95832ac11a61ed3062587eac110a1ea31a538348c3e260893055a4d29e7b8e20269253c79ac1cc538a7861282822514f1f530b698829e11a61ed30f958f2b415f927278f35838ac428d2b27867e87a8c464f1f3d1cb94f49e3ea625270b694d49e7a9a1f7c9293c234c3da61f2b0f358b89a424f1ed30f358e5ca5c4f2655067e4d89e2de20c250412828241a321fe106cc4f09e7c6223869613c79b452e63edd0fe54e09e2de21fff0fc485d32404f1ea30731890f411a61fcb11fe879b4164631e118c04f71e14d61e6b046987b4c3e560bab061588b4415f93ec786de85ef44d8d36c78664828224d8f30c707314eb1e3e0a0885055b4cb1e17561fab1e63c234c3da61fcb0535832ac628d28c786de833f2618f0a6b0f358234c3da61f2b061588982768f1ef10456859f4105a1ec9189e82c644079254785828348a728f1e6d04de833f2628f0cfd10a3c7a8c2f7a0dbd07318c6043cd93a478574879b2548f08ad04d185ff43ffa08a29623cb8741cc5344786f582e1a488f1ef106248caca508f09a31ff98b284430d3f8786758366c64013787865e8db7415fa1fed1af087caa470f2973067e4f61e14a63bed057e4d61e100216f105cc87a642ec20d1890c3cc374102a26350f9d8364417d62ab29543c27ec4a023cf29143c3004115a09a314408ca5441160deb04f587b6c17b616bb06dd87eec180e0d070b4387a1c170e303b100387c64680e09631ba5837143f020b6d0476835dc102a0b250bbb8c2ac59f63dab0bdb4d01e134616e3045282054158a232a9003c30043de208ad04d18c8ac107230fb1afd85b8c114a3cdb040a4d7ee115a09a304b187b141b0608150b5182c9459f61f2d06668fcec7a420b39068e821e259f717fb1e7982fac7e760c9b14664c3ee115a09a30b3e8b0ec12c63f6b1fdd82db42f6e17771f9d85ea4128a0cbd066687cb41bf617fb0f7582fac2e0e0947064d87af44ee61f5105018278417320cf30f6b87b4c1c620c0b0bdc4feee13463cf3123a87cb4114e0a9704cf82f3c195e169f06898c3cc128a0cbd040a8366c3f8a0aeb0bd485c6c3ea209e1051b82e643ee608f3046982b4c19660a6b05458a14459593f3b860087bc4115a1ea904d487e0416da08ed06bb8f8ec61ba08150b4482c941b36342118554f8ee1346167d05b28344c3e5a09fb05758336c110e2d94961dc7bc4134616e304528cf6c1029303b8f788268c72d6355b0b7182294102a3adb19edc876c1bf617fb0f7582fac12760c9b0be2839243ea121db8f7887cb42e5a0d4904168a72a75b70c010f78822b413463cdb904a85b142d1229a106cd82e6c15d61eeb0fbd827ec15b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd705f48b0bc73861e85060b58986115a1eed3dd08820487420deb0fe5820ac3f760c0705c38234c15a616ed06a582eac12162ced18f687be43e2a0cd70421823d4529e0a030f915ee861472326d0ff3821a42ed2317713708d9f2874308ad1040837ac3f760c0705c385bb459da1f1520d082be41c1608d305398352c8942367ca0d0c5da43fce2a870f9682934ef022409060b8335c3d0a2c2ead50c89b411e20ae9069982ccc3e6608d305698374c3f960b4b04b9879b474ee0e18a250c7fb411e978a1840085bc499020b610bb087d8411c20c090ba385b1c2e4e0c6706b3828042d6252c11f0693f04ec4208f1069985ccc3e6608b3046987b4c1ba617d30705829ac19560973063596e041c3231ed0bb482ba43ece17c70f36829a417da602104135d8861c62330d041385da415d217c70f369e08411a609f30705824e43df20b430fb387a1488422589134f8229a88433def04535e08614e61f2b1544838643ece0bed3010c7a1415fa1eb5045389a7c7bdd4fc18f5187f2c10560c2b05158234c15a61ed306e9834cc10e60a730fb987cac1756090b0b59879ac2fe608f1050c8386463da0e310bb487d9c104e09390be387a143df21f43073187b8ce582096906e38c604158a1eb51b4f8a11ae58308bd06cc54b063d4617a106b88229c4b1246410fe5820ac18560a2b046982b4c3da60dd3053987fcc17560b6b0b798242c19961e6b0bf98c7b43ece75410bac82be44416367d0be3824e43e860ab9051c8aa1c1cc61f2d05268b1a2ea83176905f485f1c14722a8710408f7bc2e5a0deb0f4287b343f760c0704138a53c73860ad50bbc85e541019464184569b60411a609f30705829acb7021769057485f1c3cda0a39154387bb441021f2d06f5829343f760c070b768b3b43e2a77810413824e43df20b43328087d9aef03428106418282c15ea17d30fa556e067a1a220b04618c53c3cda080b053482b4c2ce6367cb6c0c29cc3ee61ff305d58c7b43ece718106f58ff9c5b5a2a6cb8c0c7eec180e0b8714a78b0bc15aa1e850bca8209c8502367d0534879b41186220b05858374c2e560dbd0bce50a0615d20be90f368320c2f714c818b7887a8ce8021f8504938345c18ee172f0437879bc2d6245010bd08218464ee0d71065787d4c19a616d3046982b4c3da61ff305d58242c2d6631ed18bb87be416de084f0461828e465ae65018f428f7ba8a03080130008a1b42ed20ae906748213c3cda0a391aff826043ea608d30699829cc3e560bab04788386463da0e3105f682dbc2d9e0afd0f4287ad4450e269f06575d00673fe08010b7885ac414123f0d06598234c1a660a7319ff5800610021fcb07158234c2fa60d33053982f4c67ff08f1050c828c45bff0ce904c04d7fe14623fa718724e7fe10c20a6115604c7fe3d460a6304338295c59ca3dd514284ebfe3d4633f71d9f837742fba0a6304338299c12ae0bf7040f834fc155a0ba30fd185ac450fe17a1193b85a7c3ea60cd304e98234c15a60dd3069987cac121617f30fb88b3941c620a530617824e42e7e1e8518bb8fbd47bde174e943fc200419e23f0d069982ccc2e661f33046982b4c3da60dd3053582d2c13560cab04b98b39441820a19070c8294c3d6a1769067485cfc7dea174f180f82604185e1683051882f043d0a0af5052687cb42d3e269f15434ecfe7c7e313f1c9f891dc453e086105308f1bc64ed393f84938345c6abd313f85b085d1c6abd3e3f840085bc45abe0861053085ac45bbe1f6104708302454da0a390be385da4104a17590b7987bcc15a61ed306f98342c59ba31770bd4824e25bbf16f10f518c9dc3ea60cd30b698274c17a608d3056987b4c1ba617d306998322c12561f2b04858332c3cd617f3071587dc410620e3119af87e1462ee0a3904274cd7e127226551d078ab025abf3e0d114f4d57e2de2231f0bd08ec7c453e16c70b938319c1ace09f105f885ac419e20d330b9987ccc116608d30f698374c2fa60cb30fe5829ac1956097306358995414320e191a8782ba43ece1e6d053482fb4104e0afd0f4287ad46d3f27b7134fc3004659a2a9f84b0835842e81229f840085ac419e20d330f998234c1ba61f530fe5825cc14320ce905748dad2763f08010b788e47c3d45231f840085bc43d46326f16f78e47e2f0a1f85051385ac419e20d330f998234c1ba61f53070587f2c12e61ef91dd38230c19d236b4940fcee547569301f8400838c415e223d30699831a45fc13bef8634829a4130216e90f364f7be10ea228696f7c20042d620cf1069985ccc3e6608b3046987b4c1ba617d30fa987f2c14d60cab04b9831ac14320e19067482ba42ed21e6d1872829a417da086904c08371c2d8e172706338359c104e17c705628995463da0afd0fb387ad43d0a30dd14238fdb46e95326f843082984435d3c6f8b5887d4c19a616d304e98234c15a61ed306e9834cc1916092b0f958242c19961e6b0bf987dc44caa083107188ab0412723a0e90d7c20042de2204f0fb0830242d8e172706338359c114e25891ff385ac41bd60a3b0fdd8301c170e2fcf161787d9c14a6281d18f682d0c17560c6b046985f4c13e60e0b0fe5829ac11661f710718824e43df22fa70512888be15d23fa30f364b0be115a294f17f38e0be2d460ad50b6a83974113a16ec97e7cc93c6b9e1e8519678209c3f960e310469834cc3ee135cf8fb38261463da0b43171985ce417560be90469827cc1c16093917d34cb3e3d0a0827071887dc41a660b33046982b4c15e608cb05358202c629e294f056a85e54101a1ecd0b968aa1c2f8e087d0bb48ef9a529f3fb504564c53e3d4608c30fa1879b41cc60a69064182d142f71324f8529899543ece0a6b0f428234c104e0d33071887dc2409f08010b7887a8c13021f53066985b4c13a60bd3046982b4c3da60dd30be9834cc1916092b0f958242c199616b30f3585fcc1c562d0f0bc287e1418ee172f0437879bc195e206d1ff385ac41bd61f710f7c838c4108616cf0f428bf9a5a1f16b114874d43e1a46) (ReplayFast.packedGroup 6 0xa730bc58292c18560a19070c92924cb121e6cb524c7e34d0914a4985f690e22e49367892a24829cc3ce608d30f6987f2c195628c70f365512614320ae91e33511264dce1e9d06ce8a0f2d093269f12d696f84410150498fea8ae5c3cea1694bfc4c3004188e3ff306f58358412c239f0b3c4df62415fa08ab065582b4c3da61f8b0f39838648713081d0bea5f62617da0e1936c4c29cc798e1e72bac4c7cb4ab1343110b9659626173a1e9d065a5e6262f520945070c898dc137171898400828641c320ce91b1a5fa263e565c891af05ba262de21ea30f36826f43d3a0a190539879cc11a61ed3053585a2c1cc60b850bc283592b91308010f95832ac11a61ed30fa9879cc14320e190b748d8d291131e7318728ef82a113173d04348b18281130afd067e85cf476816f099da0879b419fa08e91a5b59c269ca21688a384c2a8cd61216a2ad84c32f41ba96b0984568268c2d8609c317db58c262dda0ac30b715f4262de21fcb06158234c3da60c8b0b598a1445cd1790984d197ec412c65a71065785a7c12ee0a97045387dbc133e0c393fb887ad43f6a75f126048b1dcba221ea30fe5829ac1cc61f3d057e9702619561ed32b985302616ba7009040a83914138a16c5054782f3c197a6a70b804c22b41676173b0575837ac100e0b87115a82a8c2d461fcb061582b0c2d8608d30f6985bb4113e0d330b5982e0c50a21f1f16db88edaebe309a30fe282d94114a099304a7821f485e20b5d05518261c1b0e0b87057587bac1bd6095b0fc387d6c2e0e31170b8c8c15c151e0cbd047e88eb43e5542f18b788d0dc40426351067e828243e560aab0f488234c1ba60d73057987a2c19b20d650fa282462fee316f104d18a204652a0deb05c3939c4102a28470fe28264c1726094f055185cb42ed20b5d0bfd9e14410fa0beb05048326c3d221f51056c8244415e616f305478234c15a609b5169a87cac4d814e718f78827142d8a0e4910ed8e6543ea15a71843a951c2d4e322b50bd487f2c185608d30f6987dcc3e560b731ac39d1c610fa08fcaa38c7bc44b5a6be106f585cec3df60bfb159085cb41a9217cd1f9b5fec6138a0814afd8d8f443d6a2589043a87ed4195e169f04bb82a5c3ede099f285882d749962087d04be8253c456a1ea304d187f2c185608d30f698322c2d661e6b13db8a1441cc61ee30b7187e1c15d6171b0bad82cec160e09870b5192ac4184a0d64a558c59f41c8a1f4505a282054179e5d5105c185af299631ea3061c88ad43f960c2b046987b4c3e561e6b1dec823f2a1630c393058cb1dc496e7f318f95832ac11a61ed30fe595cc63ce66390b398c7a8c2f461fa3043185c4c1b4663d10f5a8962410ea0977054b87dbc2f7a4431281882d74187222b50fe5820ac185608d3056987b4c19161f2b047585acc11fa27b71428824f4197a331706b2900c4151e084307228253c15460d8705c387bac1bd61f5b044d97544627944318b788349483a20a092418c5acce0632011115a540c618726c51114b500c62de21fcb0415830ac11a60ad30f698322c3e5616f30b5982dcc1aca08fd133482822c7a34e5106f5827ac3db6083b060382e1cb9a20c01045682c542e2a2854b4e8c5bc419660bb3050487cc4199141d18f5187a9419262296b768deb44102a1ef104d182f141a9221a4bd68c268c167608bb057587fac3f0e1ffb0b71833343e595cd18600822b4134624471045915442dc60ccd05e287cb413f60dfb0bfd82bac3dd60beb062d8251c19360b49186b85d44502a38d50b768268413d20d3906e182012c6a30a6514288f75419f95d51843a82a3c12225d91062c5554612e62b9505b85154613463295104585b8c199a0bc50f968205413f63cf30575834ec19494e5193ce8268aeca30a730f39825cc11a61ed306e9827cc1c16168b0f999f2441aca0b712e28c22e412716c5198ab833f4602e3277065588394eb217851865985acc11a61ed3053985b4cc0a30c2b31c850146c7221f36bfc8c7bc42f3616db0b4487c9417220dd8b3c8d8e443fad4791ae4887c9462795b918f6d82f6c16720878b9c8c7ffca7230b3731c8cc9dc87230a193ac88e91abb2316d907285b6461a9e3def044f5d64610020a1918728b7fa8b230cb335488234c81216991851287d0ce32317bd1fab5464614663ecd0be9826f42d560cfcb748cfa045e122bb2bb48c3734462e1e9104ce85ad2f5231f29045482062d5230cb30b598234c3da61f2b06158e51af9230a250f7c572463de209a30bcd82fec188e16891df282cb2f1231f2b06558234c3da623fd0fd58388ac1235f110f5c502463e563680bf88c30e4de215f118ff6836e2de230ce739889ac442ea631e7066b832b4190a2da6b588c7c1455ae4d10b988c3194cc2153118bb88219411e143118f789c78413455d11846987cac496d4d11a28887a5aea230e550ba0554461c8623fcb288ca53c2d454511bf089a442f2233c27196388782d223661104da8cb9ae2230c55052a984462dda0d950ba05f8463dda47e106cb82ca4112a6a113308c25944caa0a6b10f88c02ad4236011066b9c0442f420a97045694f8419ce58110f728ff9c1bd60c070b768a53c50195811b5f0837acf7422080b808dff8411e20ce6b008c2c0c9dc20b22bff0c2ccc3e660ad306e982d2c12e631f1047a51f8616521e7939f056f861bd66be1860382e1c585d73e1bb708339aa7c31fbb12d6837ac3dca2080aef0c7bc413460807060382bac1bd609fb0bcd8311c5642172d38f0c23343e9a3b210b445078610d2173d060e57b862eea375705fa53b8675c228e4bb70c20042de23aff04b2826942f4a1fc905e48c7fcf14208d1066882b442da21ed10fa387b9c3e2e0e570bab96a842f420a97043a98984c6c20deb05fd8ff9c2e5a0a390f6687f9c62ee090b0b8582b4c2fa6082b0b65879b4118617f4b1b0c7eec180e0b873f30879b415d20af9070585c2c11a617d305d585b2c63da27a7066b85e5482c3294f056a5f9863f96082b046982b4c3fe60bab04858c7b4774e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218d0be9823a47a694c79bf448f602e8f32851064695c62c8f32d353c3c511e611665718bc3cca9544caa50893784521e62ea2707986d085d02a0f30c8d303cc2c8c12060b03138b57ee6188e4bb8b7dcd6ae4c9722c010fc38311c15d60deb05dd8301ce1714bb996009ece2e7730b55046a54ee619b60adb057587bac13f60b9b04239d622eb7309fb0b96556e63f960c2b07158234c3da617d3069985acc17a65f68b0dcc2b741c1d41b98fdd9af82fd731ef112d69af841bd6179b05fd85cb42f9a1fcd338456ae6176a5de13d9c992e41bd61fbb385c50ae613460d53072985b8ad9731f2d1d10834d2e9731f0d044f552e67c3a0b32b25cc27ac78920deb0bcd8311c86222b20b85cc3004115a16d5056a87a54132a75110b7653ce619de16b1129b55ce61966363d0469890f2f673179b05fd8311cab122b20b99cc33bc3e1a16eeb19cc5bc4f7b26839271c8995414d6166b06b58234c15a617d30bc58292c3d660e39177a8223c197a5b090bea85e24f8714e398b78838e45dea088f065e930e415fa2b970f9587f8411a60cb306259f0e614125c39843e87a4419694c39915b87dbc10ea59990fc582b4c11567470b41cc2c341c72088f0fb7833bc197a1f8d06c6820dc163e22b70b7787c1414a67358bdecd7764106d5bd9b4f487dbad7b31ea306258292c11a60ad30f95859acac515dd9baec87dbadbb3083104a685dd2ebb30875352482c7c14a60c8524ec9a766191a0ceea4ecd9b643e7a22b7057e822ac19560ad30f6987e2c3f566ae9059159b668eb216ef06c68c6f4e9b2288106f587b6c17b616bb06dd87eec1a0e16872a6c5d366553e0c00aa6cc7a8c652a208b115b99d6410fa0cfd0f95832ac11a61ed30625829ac3f561f3507318224c1a456759981d8293a8eb36d5905358234c17560add18f65cd66503a0afca9acc2d341025635987268240cd2b22be505ba5b5663d460e6305218273453ae0df5072587b4c159569598f9e839341ba97159a7288c182a2b308010fc98294c1b4a1fa506328399412ca26550535859ac3cd6096b06b58234c15a61ed306e985f4c1a660a730fb987fcc2f160d4b0f9585bcc2da60c2b0bb987acc93d27a99060a82854122a0d150f9385c5c112e1e770f9787bbc3fde0e1f058f87e34a7317399843e832d2a73316f10594821d4b3321e8504e7820dc19de0e310bba87dc4129a2170acccc96b4d492269f071c9af84111e0deb2d848293456416e99840085bc410a20c5106f082f847b597a99bf8c9bc64601608013a4c8d9f414320ac104c082484ca3246e91ac65d26610025099070c82c84130208c13e8c834642d32358ca84cc2fa49dd221b51ac65fc662f2e5719069b5bc66f6321f47066395c6664ee6b19050c51c66c7220cc6bd8cd2c64122e6790b58cd87a41c314b19bbf485e84bc32300b193b9a462fa3308e9043e8e2043cd94d19865f8a91c5ece0b86b28cc2b642eb23b41043482462d2330c370f9b832dc156e1ed7057382ca4b3d15e19840083004115a09e539888c9dc186e1f37065b82adc3dae0ae70fc687a1410ea3fe705eb837ac13d61fbb06038a53c2daa0e372ff48d9f415820a6904c0879b41c420a9d308857fa610020b21179b90a02efd30a19070c82ca487d208013988987a4156e1e8505eb98fa618d22dfea1f4db7a411a261e905735b7a6e62261e9061b87cdc196e0ab70f6b967a610ea6a48b4f4c21d4d09149e9854b87dbccdd24390b0f4c200419e20af106508370413014ee9865e821a46b5a1f7cb374cc9dc146d46e9865e821a46a4d5ae9bd4882002d5d31ea30f9e8378c1ba952e99170834cac5d31e850b6b82edc18720c192674c29cc617a1672aa74c2214633964e986de87df289d30b910f6c5e3a6167a3336ac74c7bc413460c45052282052a1d308db3fc88271412220c58afb4c33c415e24f69840085bc43fa20c31179851da63de20e0904e28fcdad6d309a323c882cb412c608a53fd885b32fad308010b7882ac468614d69945387cf43d4616d31c168f49c3da609bd1253525a615fa0b3d2a34545a6100216f10fff8220419020b610bb087d8411c20ce1060485d1c2d8e0e270b938369c2f4e0c6706b38280418725868b634c21f460e235d11a53551a63cda09bd1dec511a63e7a51910731561a68a9217a121e482ca4af520b0d24e487d9c14a6088513739e444154d57a9a45487e4c14a60da50fd2831944caa1f670535859ac3cd608d3056987b4c14e61f730ff985bcc18561e6d054e89624bd522a6d051c85a642f8e0be90bac57aa6115a288106f587eec180e0b870b769ed243d0a08c7041382ba4114e2e0114a785f1c2daa0ad505538aa1c113a0e3138c085cb43e460c0d0f53522a6fe5217e51600896247fe66b28bf94c9624d25208a72d9487d9c4b5a6be106f5974a47fcd5b298442994a2d65317c73194879b4bb921fcab194c23a4177a39ed067e574a614722a6d0be39cf24dd2223d6b294c231cff9260291373564a65be60826b494c7a8c140a1ee52314879b43f960c2b046987b4c3e561e6b2b14c2bf4464e0cfca314c3004115a0a9d04638229c51020deb04f587eec180e16ed301487d9c2d0a294f055385b5415aa0d950ba0829543d4e1f0d3b70580a6bf923c273fe4c3234154d5fc98f518368c3e7a2b97057e822ac15a60d8b0fc5941247b0e1694b9e4c7d14e58208bd1f8e50f26195a1eed26e45772611a61f2b1ec053726165271c90586927243ece0a5304428969c534d49c98fc68229ae39308ad059e89624a5920afd045582b4c11e61f8b39648a9b451020deb0fdd8301cea9216ecb964c21a4133152c98fc987e944caa54c905358a9b411a61f7306cc55326115a288106f587eec180e16ed3ea48294c3f4a0c65132a87d9c14d61e6b046987b4c3fe60c2b2da49ed26d09208a6ada4c7a14104e08c705348b374154e0e3121405f52615fa08ab056987e2cea9308a7167687c542fa9454984829a522f293173d04348db72d2937249132a829ac2cd61e6b046982b4c3da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69e9065785a7cf72b5785051b56e5610fa4b78b5cac2004124217210b5a54e56a1127e88b1cac7bc42d121e8933989e422db2b6995065785a7cec89559584ac88a1acb2b0e2505e651656100216c10460820d2d32b08753f4a5265613d60deb38ac8c184114a2b9cbf4adcc542f4274d9067585bac13d63c4918de82bac3dd60deb059d85becc92a1ea305ee85f7414c6173f062f85cdc14a64304b24adc254b12a0a532b0a56256af0a6895871b91914156d70958b7887a8c170a084505b787abc14a609b5148582c8c1a4609431bc385c3c60da476918305cc56dc2a1faf05b78294cda2a7a7904275b45612b26115328a8c0d46ef965158f95832acf22b08d30f6987d4c3f961e73288acc9dc63696115985b8374c606a0aab1bbe5b856cc2a0a530b9f95856870a0ab6b30ad40542e7e5785055b568563d460cbd0f9e82cf412320e630f36823a468395c15843e826d4f30a3d27169a87cac19567879046987b4c15e61e7325bc54056ffca60159672958942e6d7fe5a5a297792bfcb08ad0b96824341c1a09fb06fd87ec42f62085d0baa82bac3dd628150b76831ec2cf63ee0aef2d5d94abca7a793af2d5e141bad55e5840087a8c136a46453cc28c674552e74f93c7487cac11560aab046982b4c1ba61fcb06398362c3f160bcb0f458c6d489ca0e0306f1911246cfa0ac104c0825a42d2a0921041a83264d8d144e5840085bc4e6ca34370bf687fb4124a08191c76823044cae083504c48e09c1ac957658591826d4e9f147658466830d41c2238e1243c82352e6cb2331154254d9610ea269f051b85f5c2e6e691912d69af84fd720e391486837ac126e0e1b044d85e6c17f60c472fdc8ac842e5a1ecd3a22826d410fa6bd90fa089b243f2a16910b5a529963d461efd04fe837f417fa0c63048f8267c10ea70a5050287b9418726da50bd08a2041bd609eb0fdd8301c116e6ba514a79a614faf21795193b8337c19a616b11da887fd2d74b08bf05298288c175608d30fa98c9dafb4b16c90506829c2db4b65a5045f8294ce64a0a22b2d2c7a14116e0e2f38929e624119e0b8f2d529d364789231bd0f668337c2d620e5f0bfa944941c623f65046556a9651022a8738e2837ac2e5a1f2d0fdd8301c1cbe1ecd05268a53cd30a0e313ebc85e543eea0cdf2452cdd5c1be970a5861c91c941c7221f505c7822dc3e0a5625043e832f4ce4b09b50fbe51c96d49208bf05298288c110a732585d5821ac18d608d306e985f4c3ea60cb304b9822cc95f208b6a292c5c6410b179258ba9822fc190a08b6a492c32f43ef9712584129d892a24b09a5142887be44a9a0ab2af12c33c4a5d21ef8a712c36c42e8176258bb48f932ac4b1f2b06558234c3da61f5339c25a896a44a3be10b528e3d2a44b1fa91e3099c12844b0b2306919109464fa0ded073187c4c2ef9642586a195442884b1ea30539879cc11a61ed30fe5832ac64fa3cb30f365ff163f0e0e47057587fac16761f9b2ce2820528f8b171b064d82bac17d61f870f9d90ae4102963c58fff87a14105e78513f7c8a144ab7255c5b1c8825cc1ba61f332fb4567163de20929051485a22e38b1ef104f58fdb41bd60e091e8e57b16c58a1ea2b762ca91c688e2080bb62c7bc413f617fb057582fac1b360c9b364285a22e58b0c0104d08dd82c58b1f5305e98234c2fa60bab071582c8c48163f70b262c9fb44ca944c59523832faf18b0a19070c8f30411d26944b862c7d4476ca4c84b062c20042de20cd1056885b443da20e570bab93442ce8b1ea305918348c6a1e09031b9b52d16c68a0bd31ad888cd2c68b1f5305e98234c2fa61f2b05d5838ac1a460b23193e837b4506159458b5882be2d28b08010fd4821a479015145851c88574136d41458b4f8229c9c895e4584798e4741c314e4584cf92912ec8b0b9f052987c7c8c8b09b51485981e2b48b0c011fc387bc2948b0a970fb79b112a48b096514288f754f3097c459340834cab88b0de90ffc5b116136a51592bc25d11618021ef10456896b4659a25550ba08252412a20da1046a82b54d30a091d04038cd5417297785a1c295e16136a4d69125b87cac195608d30f699ce16196617330f3992be2870b0965132a829ac3cd608d30f69834cc14e616d32b8c5e616136a24b6acc2c26d4566d69858fc690582930b294f385c5c6163dd60ddb063c5861613ba1f54a0c2c3004115a167d04238deacff11768585188dc24e50a0b2305818240c3cda29731d045ca163f960c2b046987b4c1a6616b319045b2161a220950a642c7bc43e5a300904fd85fec15d60beb06cd8326c2ea21f5104c88a342810b08010b78832842e620a1905048cf5414e5670584008366413821e98ad82c7d4c2da608d30f69834cc2d6672f8a182c20042de2177d18ff87cac195608d30f6987d4c1966173323025a416100216f104b28995414d61e6b06b58234c3da617d3069985b4c3d66460585789881419e15a058f788268c171a3382b902c8a7cf0a22850b102c28c410622f30be02df5a419e15c0585d5831ac75ba08d30be982f243ea608b31379560163d46277d1f3e85bc43d460bab0bd587eac18d608d3056987b4c2fa60cb304f98382c2ed6168b04598a1448bf20e6305128390c1aca0d45050487cc43ee25c510f7c517e62de20d0305a287cf410260b4d1c8b547e63d460a6b1cf08fa5afdf31f5305e98234c2fa60a7307158386414320a691d2356be653ca3bad374c52be650a25718b97cca144503d52f98f788268c2f360bfb13c082134189a092cba7cc7a8c17561fab046987b4c3f960a6b0655925a419f950f9b03c87eac3da60cab3c7482bf2def309030fa28eecaeef308010fb4823a413021e6d0b6082c0c83c14b79840085da410323be705608ca02faf30c01045685b54e2220ad4babcc7d4c17a608d30be9829cc3e560e2b1a1683862e2f30c8d20bc545e6416a6478b0bcde524b4f14179a83c953a4ae720bab06358234c2fa61f5304599d1e2f4f30a391143569e694f20861263c529e6f2924c79193b8298417a6) (ReplayFast.packedGroup 6 0x9b526b49f1b419ae426db11682adaf8db7eb920dc837ace9ea646d067394d92c8db586d2236c365c3e1a1e96ac36cc9dcf30a61b529ca8d632a0db0deb20dc581b61b8238e4a036c208c18725bacafd6da0343d456fad8b7887a8c154a0e25049282824a6b20e62add6dceb42e6e0c8d062f5ceb63f225aad1aeb821d43f561ed30655826d419fa0afd0f788268c10fa08cf10fa8d1ac550e7f890f9685cb4197a0b8f1f5e8397c2e36170d05758337c1b363d82ad56dce34f45a17e5160087e1c15d6171b04da952b2b95b0afd1f4082cf43e7a23d6aa56d8e34d15a08753fc49b4d4f85968ad84009e614d7b22bd70f95822ac195608d3056987b4c1ae60af30be587f2c16560a6b0fb5834ac3fa61e7331c8938b42e1a08753fc485d441bae0891043e96854636a59cd059082fa4eef208e904c0824643cda0a951668830729c5b1fff0b46930b410ea7f8906eb5e8b6136a087525165a8b61c9a27e0a516d9f34191a16af3058588b6fe627984a116cefbc10017c2d985b8c0d41ba62cb6a616c200410fa5a1518da9bf34d72a0981056085b046cfa08e90f36830741846242111fe5bf363dea09cd04fa8f2dcf12167cdb6a698e34a79a30b706e9828ac1556260aa9e6de614d7b21f2b06558234c3da60af30fe587f4c3ce66ecd2dca8c6d2b39b08010fff8d9f415820e6104909ae54ca32360132ca5bb367d6e08010f788268c1bae290d3fc48aa1c3e5a172d0f6687f342f9a16e30f71833346e2e168906cd82bac1836171b0fa885d447d7a089104eb87c442d6a53950fa085c841cc16f4d9b3e8286464ee09710fa98334c13a608d305698374c1916090b0bf98359462ee5d4d8f9c824e2da9b0c01045697ee4df7264b92ef0837ac10360a9b0fdd825ec2ef65435053a833943dca0a391f5b9d1342dda2ced0fce82174132a0d0d0ba082ec4134276c50f9687d34119a0c3514d082542e89b0c0104568268c1c3a0a1d048e8347411aa0a550ba083844d9720a210fa68233453420b3104a896e4440aa1fcd2ff285cb42f863ea4b9c6c339c191a1e96b1c6c7d4c17a608d30be987cac1c56260abac6d69d43f2608e50bf28b0042ea609530fc38311c15d60deb05dd8241c13d609b50f51962343dfa09fd063182d5c181e091f045f8288c175608d306599e494133e74d9043a8ffcc116e08cf142887f64a1e9588d840085bc4ee1a0cd1056885b443da208090f7387c5c14ae7f10bb86c7a8cca1a0bdd0bee8298c2e7e0b7d0f95832ac11a61ed30fa9832cc2e661e730b9b8321418724af8b286c30e4ac1a690d15ea97fd2d21b760d055b828dc10ea4185357a8cb1c1bae3ac72af282c8aec1b3ac73622558362e5e0b6f0beb832bc190a087520c29b4d2e41b5df526b49103412ca26550535835ac11a617d3061987accdd31440d8f51947d453ca680d865987acc8b2208d30be987cac1ad62c46affac3004115a167d058a85c541ada1f6d30c2823bab7eb0a6b0f358234c3da60a730b699add287eb1e6b0f6992222bbeb4d691dd65b7d6b5725de114a75d7d62de21ea306b283094144a0a09073182d3458d171f5939b82002a3eb1ea326b49ebd411a60c330f959ba6415fa1eb322c887cf47ba17af58659829acdce96af58fa985b4c17a63d27046987b4c2fa61f2b13935b3d6180e0b8732885d3d62e760bfb159085cb43de209a338ac8c1841726399ca87ac2eac10d60c6b04698374c2fa61f5304b9911e2aeeb0cb30b598234c3da60a7335bac30ac87214b7584da935a2e6eb0a53287c54dd61a6608b317998234c2fa60c6b05918cccc47f955758b7882bc419e208310b9882824196608d305d58aa241a461e6d0b4e8fe42dceb1ea3374c911a44069567585c18360cc6114675bc289fbe4ab895a758fc893ed43dce0c7705fb8303c120a0c393bc287b5ad8eb08d30f959e612e8eb1f2b06558234c3da61f530fe5879cc636a08250bb48d9f43f5217a91ca657ed6164a44e9156a53ed62de263b5040487c5c14ae0b57054b821d419ce1f05061c98312c76b4a6532da85cbc103e0c370f82830e4ef0955b584da945e2cb6b6ad5050287b94edaa08752bea9bf54836a5534b0dad94547b0141b58b7887a8c170a178506f885fc4d66a0c392b9a8ff9c1bd609eb0fdd8301c136a290b0beb85abc896a0b6f14a799754faf24c810f57512d616460d2306a182c0c3cda1fcb07158234c2fa60a7305e98c9dcc0020cf9050c55cd6e9b231bd0beb87abcedc216aeb59ac5a14150a0b6f0b67830e4136a290b10cb82c8ada6b084f181a9945419f95535bc1a830e4926a17a13cc2826d4f9a949359ff3837ac13d61fbb0603960d43d460ab73cc2826d43d0a294f0f95822ac17ae7d79071b8234c15a60937053585dacb86b4c3534c88398a986b1f3d05a28f45aa86b0c01386291d9499097835861c95e12b06b798504da8a42c3e56254705918234cc8497fd598f682d0c436d6fd58f518298c18726014abeac7a8c14a60e6504b294f5417ba17dd053197552a7ab535505b785a142fae65d50bd09d364453e31bd0f57597567fce0deb04f587eec180e294f3ebc85abc75fe1eaea0eac28641c320ce905748ed5a9dab17e104245db56195e169f2d6a83994870a0a36ad6ac30e4f7296ad58482830e4c5a972d58b698f084bd8962d5b6ca8208cfea97cd5a6b4973563e560cab046987b4ca9ab1fcb0f3990e4289ab1fcb06158234c3da60d33053985acc95f160d586158c6d281ab0875134f5fd569aaa73550fd7832bcd3d209b5051c8c1b42fae084f328a8c0d492497355b1aa94d56136a5158b1aac7a8c17ba17dd2eaac5cdcac4a6724a6aac7a8caf2a0a39071c9c55414c6169f167295894a6c9715584da9c952a2ab177d193b87ef4fcab1f530b6982f4c6c1a08d30f6985f4c154a0d590fb9879ac1c56374cb92ac5bc43d46645505c285e14108a0caf042785c3cc2f25364b22ad7e54ebca087d1c10833f490ab1f2b06558234c3da61fcb0f398c6d2bf2b4f95362294d929f2b094f105a828daaf2b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fb8b561cbc2411f94ac38bde9cb0e139a0a92a961df30c893962c384338259ca2d17cc3adfa89952b987179b05fd8311cb40974c384568268c2dfa17fd0ffe8200c18061f6306b385d5c101e1e6f070f834fc12da176d06b182d8c1b3e1ef1065b9e7f4f406564305dd87eec15d60deb048d8366c11360bfb3ca19f2f42d1217e511765e50e18021ef107049790c134272c504a885f9412921f2caf21ca05412a21f51051c85e42ac871ef12f019320c1c1256833c2185f642eca1ee5051c8333c3e0a744305758261cf2f974438b4d8396c2fb65c4504385e10e18021ef10b3e88204488e0deb04f58266c17b60b870ba0831c410e20c1104af87d442e361f1b064d82bac3dd60beb063d87d6c2e0e17fb0b9687cb4de7a0a0d06a485af411aa09b50610839642cf2178f0497820e42e0a7683226285a14197d768386469cdd2ad070c0106c0925f4a506208106f5827ac2d76583ca941c5f643dca0a3922628333c190a597ca641c7bc42cfa5ffd3b8182b242d92172d05fd85fec1bd60beb068382e1c193617510f728228c13b97703860087bc42d120d9b05cd85e6c15d61eeb06f58306c2e361f7b04fd87a6c13d6172d0f969440c1b020ba104d09cb1411aa0951071c943f2a2070c01063885d04141a539caf01c5d4c197e0c8504af83234136a0c3939ba5e80e16ba72030ba982b74197d7203860087bc4a0060e09300182b541742640305758261c8f3964038b4d831c4141a172d05fd837ac170e479ca801d7ff4c007087b05f585e1c8f395ffd860087bc42daa0ad505d090ff415d609fb0b9685b24141a16890638897c4173543fd860087bc419d60d9b0f5d85d042d1273dd04108bd82f3fb1ef13a3e85f642fca1ee5051c838e4199e178f0f82983f4ab6a0b5d23ce8261c1b0e0b870bc382bac3dd60deb05f58366c3d760a1b047d8226c17f6087b0b4485cb43e5a16d50f6487f3412a26b9d287ec30d43e2160fd8f7883824cefa087b05f585e1c898a479d2cbe59df61802657d06c08304412be537d21be91e72a6fb757d226290df6130e0b870575837ac123625e4babec294c191a27b2b2bed19f492fa797da262965f614a67add13d9525f61802098706c382e1c15d61eeb06f5833ac15f60abb05fd99f742e81467d860082d748f3a0ad504c382e1c15d60deb067582bec17f6174125ee85cb2e8fb1ef1235e833ac2dd609eb057587bac1bd6171b04ed832ec177609bb05bd85e6c410217510fa887e4c2dca0de50ba9832fc160a69bd0608824441a220c490bc7831e41072095f05ca824bc191a16d505ae96012d37b1ef11e8e85a24199e09910f6487f64121a0adf05aa8223415aa0b5d2c1a51af6ae7a1f930ba9832fc190a0add04af8323418724644be5ec7bc4177617bb0fdd82bac3dd60deb06cd823ec11360bfb0b4485d443ea25a450f64838442d9a0d2cb79ec2334132a1ed514ca55cf6100216f10f7888204652a0deb05ed85aec1b761fbb0bbd8341c170e5add268c9bb1414a60c8523ce9eb74d3ba0e090f448911c12be583d0fa0830443ea20c9b05f585fec2e5a1f2d0f6683524102a0c790fe2824bce5aa1f0304c082c8c17565c0504698348412420cb305d98a1446d8d583d860085d04ffba17510fa8836841a222b16bfeec5c6c19360aeb05f582bec2ff667dd8b9687cb4119a0b95046a92f7614aa0a2cb9eec7bc42e361f1b064d82bac3dd60beb06cd823ec2ff616890b9687cb43f9a6b9cb4eec59f4ed3a1ef10b8d8326c15d60beb06cd85fec2d12172d0fe682b7c18725984bd6ec323412bd5add8502826d4e1ba0d9b057585c6c2ea21f51234e82d7418724d69193b96fd44caa4b1d2a4e85e3c69ba0cceb86ec2004180216f13cce82bac8cba1e8904af91e741872665d065f87a14125e785107188a14414120c250f989f9743e1a0adf04868343414aa1ecd0ba09abd43e82327704c09075415220a7304699a742fcbb1f7106998234c3ea61fcb193b919d2ccbb0a5338bc5197618021ef10b4490e743e360c9b0f7582fac11f617fb0b9687cb43f9a0adf35ce85d041c420c3923ce82004d5ea524504c09b11464ee088d065f87a14125e16b120ea830c4aaa1479d85ae82b743e460cbeb5cec30041b020b5529cec2354132a16cca1cec30043de217510fa8969143d920991041082434e771799d8b8d827ec6e01699d860087bc417421741041087d4419360beb0bfd9f6942e59769d8ba887d4413ba469d860085b5415aa0821383c52a763ffe0b36b94ec7ffc153d529d85219c642c53b1f3d351650a761a8a1fd105b8952e41b714c9d854b9d276be3a0a36aa4ed2154b959649d969a90222893b5cd53cc25e2763de2179b06ad85b6c2e760cfb05fd82a1c546e1688af8ec267cd63a32770b4f832bc96e9671d8b9687d3466297b1d84da982c2b63b2ed50b445ac76195e531ca58ec32f4a72a0afca98ec26d42d3e431db28e9d5e4ac3a75910f3987b4c19567984b28ec32b4d23a0cfd1e939fcc2d23b1e9d050c829cc3ce608d30f69832cc3f960cab14288b874dd11561d8f3699876d8ea1fcaa30ec7d4c7a4e312d046987a7466c9721d8539879cc11a61ed30fe5832ac59ca1e6ca60ed01b4efda08bf0ba9821d4116e401d06f585e6c17f60c472d028a6da803b09eb0fdd8301c529e7d7914db5dfb63d4666ed05ee85f74107a0a570556836b42e7e175304da82df43e5608ab06558234c15a61ed30fa9823cc3ce60c390b9b8c9dc1c320a1927769a7a41c723ef535128263a9ddb08010f4298fa4185d66edbc768385c16de09b5061c821d42fae6d35051c8ff9c1bd609eb0fdd8301c529e16af3ebc87c343d5d78eda7b685f9458021753066b830e410ea7f8904da82b3cc36a0ab6a7b6c30e410ea4a6d0f729cdb419ae09b5357a909b296db6391055b5cdb63d461fff0f42826d49ad23fe706f58af5cf30a09eb0fdd8301c3e5608ab06558a53c11a60ad30f699f5e43f960a6b0bb5879ccf4da098d0f46970d417ad7a6da23698e42b4db0e1921168286294db) (ReplayFast.packedGroup 6 0x1fcb06158234c3da60c8b0f95879ac1aca08fd0fa28e5cad3e765732f799d5cc106e0ab704639fbce14a647c2af79dbdcc163e1f67066b85c7c2e7e08bf05b782b3c3fb208751ff3837ac13d61fbb06038eb1c136a20b52c799945489667d193a9182862b1e70b5d115a9f5e4185616df0f6985accfee728513f298357adee70a5333b99ddce15ba577384da98b0acee775732db982cbc88e55b738400911cc142a0e15048a834542e2e17ef050f8293c3fb27052bab9c3004ace608acb2b9d25cc144e0b2f0b97991cc16dd4973840085bc4dce616810ff887c5cc8e60cd6b739c3004115a7a732b39c2c542e2a2bd510ca5e9cee4e61fad0433991cc2e7d7273b8d9931cc118e1f670642821d4ff925594a639de1cc156e08373239c294c88e73ac73bd95e1ce100209b53fd9828541c2a0915068a830e4c6717fb3861c95ecc14a60c853bd9c2b74b78557b384d1821d47fce7f8924ca9af0c550e0deb1d6385cb43f76559506af87c342dbe7d790be682d742dc64d691ba58c9dcec461f8eb8d9c31b412ce08bf045b8294c190a32b7376153ace1b6a6133115a87f2c18560e2b046987b4c2fa60c330b5982f4cb5f142b3848782b74aca61776b659c7f845b594cb38f5997eb42fa60d6b132a512ce3f960c2b046987b4c3e561e6b132a9e612c1670d052b999ca12fe6716f53ac957cce134a3724b799c32f43d314f3385949d632ee670af12b99c33c414622c8ca399c7a8c1aca09250731822f42efa3f4d1da058cce404228510f5192154c2a60afd067e8fa04177a493318c085f8ce43a39a8a499c7a8c1cc643f511eb584ce1b6a720ca099d70cccc657e3384568a53c8572382f190b5d8ce3ffe7b1d059b598ce111a50f529ba92d1416460d232b8c8290c12860a73046988ff2b86728510446832cc11a60bab05918348c148609431b5e5a0ce3da616d3193b5c0ce18621fd104c08282419d20c251436822e41ac977d3840087ffcfdf241d531e2859cc3ce60973056987b4c1ba6080b0b4587ccc1b960a8d071882dc419621f3104c098d4c7f0169d3915a87d743f96082b0615838ac11a60ad30f6985f4c1a660a7306458242c2d661e6b05e98a1444caa3277226982dc419621f311dab8fe04e9a71fe906a287de41ac944d3840085bc418621fd104c08282419d22aad065c87fa2fea76d93073157d4e14aa1fb1068653d4e13ca45c2bba9c5d4cdaa65ac304f2941b2f6a71f3305b8832c43e620981050498d4e18d20d4506b2825e43d716d538f788268cdbea084d0f96827ec17f60aeb06f5833ac100e1fbb24c25854e191679150b455f94e3e1a2476af29cbbcc48ed6e53856e87cfa9ca70d2d0ff2824b2aca70b293ac6832343dad7a53864694dd4968a0801193b91354ed0a09812aba87f24179228512042832cc4d6208d315085e14e13460bfb062399c745641705384da98ce2a0a71e8906625814e2d627c90a029c5bc43d4631ed129b82eac2f5609b1046982b4c14120a6b05a58398c12060d4d05ba58e4e146e0d8d049b5f64e2dae0c85199e5b64e124a72c2a6c9c21f4d5857593841182a5cb7460deb0bcd8296c1ab608db0b9d833ec17f61f0706238351c168e44e304c382bac2d361ebb0f3d835ecc0261697045382abc133e0caf0fda87dbc2d3e0a37115a830e419ba1f050fe5820ac18560a2b07158234c15a61ed306e985f4c1a660c8b06a587cac3d5616f30b5982dcc3cd6094b05e98a1444caa0c75193b9944c14720e3904a79404c151d6513840085bc43d461f1f39098253c10fa08fd0f9e832f41cc6091904928fb941aca403104c0825341a8a0d89064a85a0c19e972138b7887bc41346789d070487a246e3a639505048205414a208a50b71833343e620b4905e882dc2a0270cbd3a385804ec5860aaf04d1830e42d2e1f6f04cf85a7c195e758d285187ed4120a0a37230e9d48c1c320ba92af18258c2d8617cd30f182cb2abc71ef104d185b8cc8c672e30b4489dcc127a6ae331c85878e3de208ad169b829d41c1226d5048693e8c12aa0c5d043885c942f256ae38fe58829c185572e384d187f34165a0d1304899d48c1c320ba92711838e4d6d24524a271c229c2d2e0caf055787dbc133e169f061c87ed4146e08ad04d1859f43e0a7e630b7185b0c2f9a0aa3045182cb416ba0e1d357a85af464ee7523070c82ea492c60e390f7885b34d6d2371d04a48d1d292c70a8f2e91832f410d27e8932745f98ee8c60b5d115a87d742d461fcb0615838ac14060d83046987b4c2fa60bcf0f8f834cc3fe616b305e98c9dcf5457463b57a9518e64ee6022b231c7bc413460a1306098384c1b060b2d05e787f342f52168905478244480454fa3860085b0c2f9a0e0d048682e841aa95ba3860382e1c187208ad3a5182d74154616a304e18280c2dda0b830fb78267c2d3e08a7065787c7c179e0e052e5188ad43eba1fcb06158234c3da60d330ff985acc146e7aa38b78838c450a20b710f98832c414123b5706a285ee2b9470a37115a8d20464ed74a3b16195c8c155e1f6f04cf85a7c195e16973ac69428e3ffe09053a4e935a44caa327705358b8343d1957238b4b82abc1002169f2191828541c2a0915068a82cbca045432384828267c8a455d23854792c7410d264c4ba91c29cc11a60a6b33115148eb7ea0caf230e89954db12661d21c85448e4caa0a6b0f358234c3da60a7330285388e8c467822bb11d6fd4e3126623932a9b6228c4716f10f5182e14108a170f065e9670cd8461e6d17a6821a4bc896c238fe5838ac11a617d3053982f4ce3117823a30e96fd44caa6d8938c482a3aa0470a1f319c5808e8c3a52c2a011c38e41cb17fc38f7887e1c1c8e0aeb0ff5827ec3f363f24a3e1c2b74110a5bc3a0369d632d787080706038281c15d60deb0ff585c6c2f3617eb1b0e5370e165231bd3a6c5570e1c6216b129885170e83720deb297c5670e1b7a0ae91d665270e637a5cc33a6c837ac3f760c0714a79f5e2dd874c1d3ac653b0e3ea60bd3046985f4c17560e2b1a8756b0ea5f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2b046982b4c3da60dd30be9834cc13660a730f658242c2d6617f305e98c9dc84760bcf049c87a149dd67f33051c8227c129e16b118bb508ee100216f10fff950ecab714c3b9428920c4a489543ba26982dc43e620cb10b588282413020a8d04a6835149da9403b8bd0830043de21fff36cd82b842dc21ee1064487b1c3e4e1fa705c0834242ea60875066387a8c134670db05ae8a53c100e0c070575837ac2e3609fb04c38311c16520b51071c85cb43e5a0a3905e387b343f8e2a553f8d9854cf18a6515132a829cc2ce608d3056987f2c3ed608f3239982a943e8a0e630b8987ef4152616e304218ec5ae1b709a30b5393e6cacb66d5b04038301c15d60deb065d82eec14f609fb04c38311c154616c30b718284c13065a5b3dd59394adab7755b3bcd8bf9aeab708ad35848270c3f0e16ed05758260c113a0b1d05dd829ec3ef609fb0faa838d4181a16cd04965596e134e1f0d374596c14e4b55a5b84d18284c18260934b92dd7e6c1b9228510fe4965ac19663cb50fe3828e411a622b505a8829cc2e36089b2d3682bac1bd60c27040387e1ce3d55f9b923b88ad4e4094f9bb67a9de6e1bd60b29044d82d441c720a3904da82f1c3f8e51793e15821f4c156542b132a5b66e13461fff28cd85d4c1aa60e530bd785b8c188e0deb04f59d362a337571b378d97c6c9e361f2f043a822b4e9b20b29067585fac642e0aeb0ff58210c16760bbb04fd8261c140e58e90b968a53c147216a30627820942ed2368d1105826bc13860c0d0b76822743ea97f1b84b2965aabe370877278d5bc6e3fae4f1b843a9dc6e1652269eab8dc7ffc2dee17af06f787ffc166e74d9398dc7ffc19d609eb0bf59586c642e0aeb06f587fac16ba69d304c38311c140e4e1b04175246e1776087b057582fac100e1f870bc382a8c9c374bcb0b515d86e1386175eab0dc7ffc19d609eb0bf582bac1bd61feb04c38311c140e42b914a791c242ebe085f0f869c812a83716f10fff87a14105e5bf52c459e14483aa285104b99df4c1ba616b10f9982dc4fbd61fd11c5359fae136a7462a3f5c30042cfa0b9105ec8394418fa0a1127128b1d287d742b920dc5f7ae3d461fff0f42820bc83aa77d310808398c3e867650acf5c37ac188e42b8a4f5ca144ec1571eb8f429b3d497962fe6a0f5dfc2c10464eeb34f48267a9dd746eb3575830543cee5bd8a375c5ca42cee69e904bb5abae18724aeb8600822b4e51660eb058a85c542e4e1f17040f826d4f1d60c3726b492a2af1d70b5d15ea9d3d41bd61fbb0faa823bac1d70c0104569c2ac3d5209a906d485b1c3dce0bf70fc08310416da08ed29b59cdae10ea0d76a9b5dd3d41bd616bb0fdd87a1c170e1ed706bb87c14bf966cab04da985aab2d717a5142887f24fa1222b51eda585ae1346602305ae88ad43eba0aa30b5187f2c10560c2b05158210c140608d3056987b4c1ba60d33053987fcc1916090b0b59879ac2fe6285135d5912ac1b6e330b2fd585b8c1b0617b73d5185ddabf571f8720c282bac164a09fb0fe185cb4f7570c0d05ca87d52d75753b929d5912ac1b6d53ab998597ed43f866dab3fe19faaadb5716f10f44823341a220a090f9687cc4184a0dfb05b8835943dd60bd107228a272fd571ef10f518268c6fba0e4505b2835943db209d9051282e441cc616890f718366c2dc60aeb06c99d6e2d957327705e985f4c1c5622b525ba512ae2ed208250b7c87fa4ba9a0d64b855c26d4a79550abbf2988ad2c15716f10f51832f411fa1f2b045582aac11a60ad306e9832cc17660b8b0625829ac3ed60db304798362c3f16176b0f45978ac154a1f450ba28398c14120dcd3b4887a44199216b50b98822c410a95e2b840085bc43d460d65071282494df5a0a090731827b43fc20b4d1d0082124c0da0834be15c25942f4a1fc932a59f4244569542b8535879ac11a61ed30f95830ac456a1f7d3e8c832f45b81402b86f59ff2e180e7bcaafe5c99543cd61ed30b69830ac64ee22b53e615ef2e170e6cf521458bf9a979708ad2b3a8268aa79769e9045382a5c2d3e0a370f829152c2f425f4b0fc382bac2e361f7b04fd8261c13aa602305ae88ad4154616a30415830ac15a61ed30bd985acc50a252cb3f998227cfca61f1ea965c268c3e5a172d050987b343d2616cd060087bc43d120949376889edc16a21fc5044885a8419921eb112565fd2eea46710aafa5d2d2c16ba22b50fe5830ac11a61ed3069985acc50a27c4aa5a5d1874996628512dfa8995489665c0936a5c33f415fa0b3d0f9e9ba22ca97461d31995152e13aa7e8b05ae88ad43f96082b0615838ac11a60ad30f6985f4c1a660c8b0f9582dac11d616b30f3582f4c50a22655193b93e2c88967c4b8f8f9f94c113e7f333a7a837ace31660b2a225c7a8c3f0e208b05759fccc130e087d044f82a8c11fa08430f9e9fd4a9f17094f3cc5837ac180e0b870b518280cab161f87072382bac3fd60b3b0fcd98e543e4a081507229d7d2ab17718b238493a2cdb21798b8f7885e6cc72a0e093c4e5c62e180e0b8723849d2e43e3d7e8ba6b49448cbe396e8b86329a4129d177c0539425da2ea93a26550535879ac11a61ed305399835295171f052a315ca2e18ee172f34f4832ba851708ad23848270c3f0e16ed05758227413f61f553c45c30342e59588b864585a2c11a61ed30fa995352c1171eaf0f8685abafe17440b0bd09a82cce16172f2305832bace175b0b0b8f9182c173d5b0b852994c2c2cee460b04bb54c2efa16091f23058267afa174d0b040f9182c2d3d4d0bb08582a5c114e3fe10fb7828dc190a0c3904da90c72e21744b321c85442e154a3626b085d182c57aa74f506f587eec1a0e5ff4bb05c2234f80a0af0b305c5d14d965460b843a9d3647ce274f4b505c5ca42d8e1ee7063b879dc17ee0c0f04878294c18720885056e9ec743dad440ba40585ca42d8e1e7721595202e100247f30f9487edc3fee0e0f0529986e42dae0885199e8323416ed47f3b4f987dbc173e0a530453830e4110a3fe1264e50fce3d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16890f719414ad32f087d041285da4c156091913445065e4caa1e6b0f69830ac456a7f4abb4bc7ffc140a1e85059b820bc187269d33a3152a5e3ffe0905224b8995414d61e6b046987b4c14e616d3061588ad4a72144978fff82cdc912e4c17049f5225e3ffe08232f8b87a14105e69d33d8e57c5eb42e7617208b9ec5c3fca59c5118e906e2f62f1f510ba8826d4bd76327733f582d74456a469d061582eec10f61ed3057582fac2d6608070fc385e1c50a242b923849246c944d41178fff838e414721e8f312382d3aec2f171b044d82bac1bd61f8721f55685e19d609eb0bf582bac1bd61feb05dd8261c188e0a073f195305e15ba7632ba0bd8b9c193e5ae7043a9061c13f60bfb0bfd82bac1bd60beb06758201c3f760c9b26f382ca4a7ce1fdf0442834dc165253e7341387f7ae7cf5ebb193b54f9e2ea641b914a787b943ea2469d0ba85379e14a60c65132a87f7c14d61e6b06b58a53c11a61ed30be99f5e43f3e0d33053985b4c18561eb3069b82d7c456a1f0d257c56b9e10ea418704fd82bac19d674d8b173c7bc4134677a7062282914155e09b538735539e15ba7a52b273d94542efa1fbd3f2a8c9dcb2d66786b873d1d9c18ca26550535879ac11a61ed3053985b4c185622b533c851d9e96ce0add04429ec743fad4b678bb785d4c3fae1f050594821d4bd7632772133900ec83720deb0b9d820541c720a390f878313c197a4b1d3f8d88ad419ba1fcb06158234c3da609b30fb98322c1316178b0f9582dac2d661e6b36dd5099e3d0a1ecf2b5d8a1448d7622b536a589184b4d944678400972b4ed1608ab065582b4c3da61f8b0fe9879cc8b2a0e61059082062ef4f618729d3821d48f4f0905051b9ec7415ba3fe10ba99afeaa74f48272a5387c14165265a6aed3c2dc43e620cb105048ed5ce9a565a7af8e82b747fc222b5066e85d4c3f960c2b07158234c3da617d304d987dcc1916098b0bc587cac16d616b30f3582f4c50a23277275d92bac1c720a3905478253c197a5786aa53c7c14824e0b2923e19bb0ced0e0b5d115a85d4ceea60c2b071587b4c2fa616b305e98a14464ee0c010f789270cc24e41eb12d69af8414720e390b6a837ac1c360b1b044d85e6c17f60c47159085cb4e88a0d810410976ec12a161278f429289a824f17a12c138208c80761e853d8e88ad418561ed30b598a1449b864a27b113942ac8d761fceb113d1aec2f9d4227840085bc4b11641d53f7c859cc12e60ad306e98202cf6a55827bb439a09e15ba7b1ca413c2ca4146e61c723e19221c2ea649c304da824dc1c6e5bc7115a9bb0c140a5364ade3c7f2c10560c2b046982b4c3da61f2b05b5823ac3cd645c720f58a434a0263674a2e3c7a8c3d0a0bd7261a8398c144a51c78fa192b0ac38f1ea30bd09d36413d631bd1e24837ac3d9a0c47160093d1c140a5f47244387a14126e0e3705eb826d4bd767f4b115a87f2c10560c2b046982b4c3da60b6b0475879ac986a0e63051287d0c5ead5f47856e8fadceb194f47b5a39da1c15ba088520f58d9d4136a4b1cb5a3c5d4cee354b478600822b43ffe0b150b8a822bc13de0bef04779861c186e1f0515ea82ca4e28e0add3d2982bbae28f76870ba99a91c1c9e0a3925758f6543d0a17a106e795aec50a246bb2d23c8ad4f6396a47aac39abac1c720c8f3123c32f4988e28513f8d9a0cc2d654c47b22399454a2aa6786b223c8ad419ba1fcb06158234c3da609b30fb98322c1316178b0f9582dac2d661e6b2bc3c26d4db7567878f5199454c2a62a553c6285df414e616730fde8234c15a60e630fe5823cc3e8a4732aac3c7b943d0a3d9506e785e84fe3646bb115a995ec8ce9618785299241a830f1ef104d182134189a4e52a743cbbcc18557687865f85c7c3e7e4486a343c2b74a1565a87865f85c7c3e7e0b9f19059a21ac50f0cbf0b8f87cfc173e16df06c69e21ae90f265537459a0cc3cd5448785949e21e173e0c393443d241c910f087504829021cae0e6ec2a043d370c156e16df06af87c34eb1a570784da821d4a60e0a39071c82b3c3f1e7b3b115a54c1e456a0c2b0f6985accaa0e4dc30b6f9fdcc156d55079440837ac13d61fbb0603963cc156d49078fc9836943f4a0c65132a829ac2cd61e6b046982b4c3da60a730ff987b2c121616d306159881c456a4b6cb103df01c456a4050be03d301c196e22b531c85301e456a6391040087ffc1652758d0f4682634cff61e8505eb96fd4bfd208190560829a413021e6d04619c7d2cff74eeb04da8a43410fa542ab5fdc7ad457aa0875359d54fee180208ad0fff82d043d5209a906d48271c1bce0a77057b87bdc2fee0a0f0fc08310416da08ed297d9abec9df61f050f6b53beee5f6090f0529835dc1b1a1ed72099823dad5f70add04879cbee3f1a0d76a97dc5bc4daf60add115a87d74121e1fcb0415830ac1c5608d3056987b4c2fa60d33053987fcc121616b305e99cdacc2f60a050f4287b5c2f6e327714289134c16e21f3106588282476ae0d450ff482de43d716d7bb9b5985ec140a67eb0f6b595ee104a176930a988404de9a0d6505398251440e5617ba13d87e4c11ca17e50ff285d4c12a62c010487835dc18720885056e906141b6e1ed7328a9e61284f7507b04878294c90f60885056e82ca4fe160e39051c87adcb82a0db6a43dc5f6416527f0aa83dc208cbf7617d9059493baabf770b2929b5838e414721eb706db832f4120a09b5043e950ac4caa08fd0f9588eb4e8e97dbb95268ac82bb771ec90bc85b6ee11fa5e2b0fa28d222ab771e85050b91aec456a63912dfa879cc4caa1ed306559b52a8377095d064e85bb2bd770bd3159a935a29d771e85235d82f3aad7716b338189e1428d771fcb0415830ac1c5608d3056987b4c2fa60d3304d9829cc3d96090b0b5982f4c847564bb84f287a142d9e673b115a87f2c1c5608d30be9834cc17a6327724e191cec3d5e55c30b5759ceeeb1a473ba4e19822af6771fcb065e9364ad6771697065382a5c16520a37261d9d18c456a1fcb0415830ac1456) (ReplayFast.packedGroup 6 0x8d10ba38279c112e22b531c882b9a85df0be50f72915bcd1de08d10ba38225c15ce22b5288a828e4102d68ef840093dbc142a0e15048a83454164e1f270b8b9c14a9edf0c010f7888ad496de0ae10b708239cec2e0950a5b7c38e4dade62e72d3a8335cfd725d6fa2368339adadf08010b7885d8411c22dad06e3515be10021f29065496ba41afa1e991d36545be3ffe17a70fd38215c18ae16f72c7b539bea41e0c39060087bc4c0de0b61057085b8419121f470f6387c9cb0de0a0506639a09c11ce1e85061395aec50a259af2d23561be198e1f0506a89d85cd04e08e6b037c7ffc9e1e77af042b8315c2dee78f6bbd7c30043de24f2f046887c2413ce08970bc08242413aa0b292f9782b5c2ea675af0f8282b9aeb5f41af057395aec50a209b528d7566be1c5646bb0be982f4c64ed51afaf5d8c9dcab7541afa0dc82b9c4b5a33cd3b0b837ac1c360d5b046d833ec17f60c47159085cb43ea217510f88822b4134616cd161b8244c102a3657042c9ec7416ba23150b6a8361c193a0b950f7582aeafe5f0c85341357cbe110a6f2fb41382b9a9e5f080104ea9fc3c16525acf0f94822a4155216e71440837ac13d6099b0f6d87eec180e612f056e82214b5d20a730f398234c3da60a6b0655826d440cd612f84568268c2cfa0e0f0ba993bac2d0a1e8524e194f9c529e6985050285b5c16720bb70fbb85c6c3e360c9b0b6a82ddc136a09bf0f8685ac415d61eeb05f59a6741b7e0bbf044385c1c2ff60abf0b9687cb410fe0c7f236797b3c12fe0d7f05bf85dfc3efe08ff067f82bfc2dfe1eff04ff837fc17fe17ff38e787efc3cfa17bf0b8e8244c2d7971cf84568268c2cfa0d93062e831f2bd9f08ad0f3f859fc14fe1ebf20dd85afa8d9f3d37335b5eb3e111a1f76ad67c2004e31e0a15070a824541a2a1717048085c04fb1e41eb050287e445102208b06f5827ac3f760c0704da9013c163e22b735ec9053c8a9e0a4f1543833bc2e5a1f2d0f66822d43e6a08910bde85d442e360aeb06cd9553c2dde170d1dae9014aaa9f1ef11ec18268a8a9f087d0bb4833f419561ed30fe9879cc1cc20a18a0a7da7642de2573939278293c10fa5c39067e8282411560ad305a59b76419dd724f9543833bc2e5a1f2d31ac87b34149a29d70f9a829ac2f7a08d31ec3820cc2f160d4b065e82f54dbb20810a027c7a14938653e7041b8273c2dde0cef064d85ac43e1a0e3105f585fec2e5a1f2d0f6682934bdc17d8f8ba98b004456e1f87057585c6c7fe61751052782244136a6bd939cc5c63ea74e7e8f0ba991f0c19ad7e8fa0f582814dd860b5d1440837ac13d61fbb060391f0c456a7d79066b87f2c10560c2b06cb87a1411a60ad30f698339c182e1e97069982dac11d61e6b0f86930d4574e51c712c05fc3e122e08770f979d05a9e1f08010fff8220419021747071385e9c1652630f0ba99ddcc3ecd630fa0f5826d4140a62c30f5182b74456a1f670fe5820ac18561e85046982b4c3da608c70413834cc16d608eb0f359270c3d4e0aa70b5887c341c624c350fb88398c134a51c6a907c20042de21fff0bec82f942fca1ee533fb85d8419c20e270bd38a9b4147217c73bb987d9c83720deb1590832f410fa09b505268b95c11f967f7860087bc4adee08d10b8487c2413ce08970bc08210412120b0924fb8221415ba0a39071c8205c2fce0cbd327382b9a93ef0ad720dc9d85c1bd60e1b058d828e41c7209d50f888e792adef08012d3b953dc3d021f290454832a42dae1f0504da8e9b4a28a0a3904db821f4be6660aaaa7bc7ffcd1ee1fa73c7bc5ebcb1ef0def254b5a3de18021ef1373b82b842dc20c890f9393acc14720e3904a887f1c178e0c9b3b0b832f417d608e70bfd8221415ba172d0f969939c3d9a0a4d04da97aec5a6a649d223387cac11560869046982b4c768251f90bb59bde42d4d6e7784009d05c142a0e15048a834543e5e7052ad3bc20042de21fff054085a0419a21ed10fa38245c10ae47c3066b9fae4837225ad06738365c1bd61f0515909bb0c149a1e9705ae88ad43e1a16d50fe587c5411a60d4b0bba5eede3ffe1eb539db821d418ad73b7b15b830e4876d63b78fff976da876f1fff36db976de10ea0baeb6dbc7ffced6e0875041f85e9c10ae16f706f7824fc14a60885260b546de14d61e6b046987b4c3e560c2b1c059e612ed6f1fff043a828facd6f309d103387cac115608d30569894f41016273cb15bc7ffcb96e08750fd3572de3ffe74b7043a85ebae96f08750fff820fc147e17a7042b85bdc175e0def3b4b87ffc2f6a0c39059b97aec3e0a32772d9b994dc13d659eb398d56cde3ffe1fe50fb282b9417ca59c53fe285e6c1bd60c0738f5820bcd3a67f4ab29bc7ffc832e67eb05ae88ad419ba1fcb0415830ac11a60ad30f69838cc1a6609b30fb987c2c1916098b0bc587cac16d616f30b5982dcc3cd62851221b838e414721e8f05a7832f4db7544378fff9915c11ca16e506a98394c857247c50fc38211c188e0a47072382bac3dd60deb05f587fac10b6175b04ed87dec130e0adb0fed82dec2df60e07064387b6c12f60c0705ad87e6ca8ae1739266b82ce4972e1e8f366b87bc4115a1fff0baf829d4a5ae0ca305c185bb418aa0d0d070685b24185952d7845685c8c1386087906b485bb2d9af1fff232b5335e180208ad0f5187ffc2cfa635704ac821f42e320a7d3055823f412321e8f049e87cf418b208590731828441ad2341d0ba085bb45baa0b69072a83572c6af16f10f5187ffc1a320b4f3b2b87a3c197a43f33305823f4154a0a090bde99c143e9231210731833c412620e4d04ba8204aecaf1fff3d2b85d7c8caf7e53042f5e95e18021ef1045682f0c19460b83053a82b342dda5f530f7485d048fd65b1caa2bc7ffcf0ad64578fff9615cf0af69d304175615e115a1fff0b9c9a65c169e4b973dcb837ac180e2fe7367a82e0c10be16ed28559d86af72f179b0b9d8311ca72d4b97865e9442c87e553978f788268c3ffe1e8f0562820543f8a08a50f92835942dc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaeb04c38a91c3d0a092f3f7c95dd450a27b3ecbc0c2005570208810640a0004114ef8010f538231c3e1a0aa6d5c0c200573020e15068a859b4163e8381058687e34828a0836c1c0c7dbc95be4fdf7c009d3642f421e850b77820dc19de3c496ac0c273c3e1a1ecd0b58838c417ea7c4529886e6073302097740c066606100281810f94822a419520aa90707945143f1af0013bd785e84c5d18181b07f82c350001be81840087ffc150216810f738245c3e2e08570baba0004152ef8012eb769a063ffe1eb53161b6a0455ae0856ed40faa042e52b000f540c7ffde50217af043a82abbe503dc810fff838fc2dee0def05f79ca74127e80013b4ba4003b903087504bbb32043ede8000e640c2c343ede0d9f23d36d20610460a974a40c7ffd61020c15044b87cbc3dde0def0ff78387c3ede08757c00820dc9e7216eed840e8205a1030c97060fb3404186da081df8087e5c1bbecd01069b6fc06de5eaf010f4fb3404146daf01fb80904cc3e6ea300fb80c7a8da6024b4529ba9d8cde60208df06c69d4fcf0a228512b8c91354ac4a477f287a90893e603cd0131c9af403a6030b0d3b199fcbcea7da301ee8082b74f2fe0b0d5e80c32dcc1fddd018fff82b7410be23373cc273406190ae50106d3833dc13be54e70fcf794063ffeae0104368219c18de081f069f82ab41b5a083f0b4f82b7459ca31ff390e87cac195608d30f6987d4c2e6657190446821d5f0021f5ed700c20043ffeda010f94821dc2cee16f70407825dc15ba08753ec9be004f59dda018fffaa8042f4e6826d500c2b74d04e0e270b938359c114e62c30f5abe0043d4e088d055388cdcce8a0bab0469827cc1c161fcb0535964a42e7209390b5882d0cffaa605311177e0061b1a4dc3256f76006e90e0d5ecc00c26d4efbde8018fff87a14f0adc8018f97912fc2eddf0018fc693f7b60031e7729fd74006a8364fdec800c2c349fbde001855b832dd800368ff225f600063ffe45ff0ba385b1c1c4e172706d385e9c18ce0d67045387d9cc58617530fc687ad495be08c72effc2ca49e364dc30b4287a9cedc20aa6a2ffd0bfca7f640ff38ff95e1415cd71ff8fff97bfc17de0c1f068f963fabdff09a30fff96bfc19c60c3f0f9f87e34af0a753ead7fd2bfcef0a0ab6a57fd4bfcef0a0cb6a97fd12fcef0a4a9ca17fc7ffc11a209170bcb8215c1cae1757054b8335c3f1a4f32ac7fc5c7cd1ff1f8d25a3523fe3ffe1edf225f87f7ac1ff4b473a0b503fe3ffe0a9f047787a7c193e169706cf9c5faceff0e672b3f51dfe14d61e6b06b58234c3da617d30699829cc2da61eb3257c575fe196616b3046987b4c1a6616d3193b94c42f2ff0ab705298221418726894b8bfd8b9c161a0caf061c82a5c2d3e08a7051b87c14d889567f860087ffc1c82094105b087d1c124e1fa7053382d9c2ece6fbf05868329c3f1a0d8d04738269c198e16a7052983214ce8a3b5d2761831ac2fa608b3193b927aadf7f0c3930df87ad4100216f106539967c2f4259bf3cdf900ec3d0a0cc706139622cb7ea56bb3f7c8995450a2422727b49c0caf37f1f050663566fe11ce0a5304428331ca9ce16a6b0dfd32cc9ad256bebf5fc21d416524dc33ac6822341b2d56bfaf1f9d3e4b57e6edf057356afe1346533f0ba99b2fc19c60e670f4f87e34ddbe753eb65fdd2fcddbe0cc6ba5fde2fc2fbe0c9f225fc7e34e82d78bfb59f91b7cef4e4edf06cf85e84ca7e28513a6c833ac3e0a0aeb04c38a91c3d0a092f3d9fd089c1c62095eb59fc2c343f1a0aaf269f54cfe8a7e7f2f0663834dcea7e0b0d3cef534fe165273deba9fd1b7c3e6e653f865b9de9a8a7f08e70f9f87f7c197e176f3bd382c34156e285105949d77abc7f0a5306328995414d61e6b046987b4c14e60c2b361f82b5c11ce0b9f3fef82c34f87f0ab73a438c82ad87f1ef12c1f822241aae16970fc69bf7c95bd583fb01f8329cffbe0b0d21c28ad52c07f1f8d238c9ff7e8dbe56df30c35bf7e2f425bf4a7efd00ec95bd77df8f519e614a36e529d04558398c15a6176b314e5cf7ef3be285122ef9d77c3f1a0b8d0f8f9977c113d75dfad4398a1ccbbf1f0538ef5177e190a41debcefcad54156e0e370442981e2e3bf32772b12891dcda9541dfbb418348c75ce200ab76fc7c14f6394edfba0b92b7c1b3d56df86ef85f7ce82d46df8fff85ebc14de0d6f3f8752b7e13461fff3a6f8238c2ece08d7071f821d4165274c2ba6fc5bc43d461fff3ddb9057c1b0a0b8504228289c124e0e17068b87edc165e0baf0fd7859bc18720b293f7982dbc2ea617d7325d9a7a4fd721eaf0b5787c34eb1a22b50fe5820ac11a60ad30fb985bcc60da0a3937998213c606a17e91e845057e3d461fff32cf831b414da1efd04fe837f417fa096705b382d5c3eae096f051f82ca4fde608bf0ba9822dc3e0a49c3066f8a6dc1cbe758d05ae96e7c3dca1e851440838bc1bd616b1071887eeca24a0ad50fb885e541a6626810ffa56e7e4b5a41b9056a85b541bd617950f8a82fec5642172d052687b34914a0b74b2cfc7a8c3ffe4d1f0fd6821b417ba17dd0fee8219c14ce09570637820fccd3e0a53059491f0acd3f173f0ba985cdc9ea609b5304f906e44b5a7eb906f587d7c17f62b210b968293418be1ecd0f869d63416ba0ad50b6a85e543e2a5d1eb04fc7b9451020deb04f587eec180e53e734c28a53c193617950b6a82fac3e2a17fb0f9685cb4149a1ecd2e8fc37545a021f34a68fc7ffc9cde1f9304298314c14a60da50fd2831941cca0965132a829ac2cd61e6b06b58234c15a61ed30be9834cc14e61f730ff985e2c1a961ecb0f558242c2da60c2b0f599e07c1c4e0d27058b9fc3c2f5d781f8400945bc85de5aef2bf7822a415521ec7070785b5c165249c32ca287ddaafdf0b2928f788ad4aee673ef04738335ced0d73ef840085bc4e3de0cd1056885b443e8e41eb0f428339c182e2fd705b882be4c122428105415c7be8e327c06a8f7c2004142a0915068a82c9c3e4e1717058f820dc136a539924e19cce2b5df) (ReplayFast.packedGroup 6 0xc3957e082b743eba22b50b4b82b5c3f96082b0615838ac95be1e85046982b4c3da617d30bd08285c1a660a7306458242c2d661e6b05e99134c50a226552ed3730463de2a81105448299c1cce567f061cbfb8410461e85061388ad4ad7628512cd77a0461872f8a0d408c7ffd7bc2a011041f830fc1872afc17400bfb83402397e106ee830e55f8222b5056e838ac3e7eec210be987a1417a60a2f193b91aeb2fc387e163f08347dfbc1c7e1fdf0a8f830fc30d6f7ef07ef86115a09a3256f9d36419d60aeb04c3bf7842ffa1ffd069f91e741872afc0d1f0c5a7c1b3e0c394f107f7861872f060def0c377c1872f460cef0c30e56dc1ede1861c87a8c3ffeb6e15cf0be7841bba0bdd0bee87f7414ce09574b707e787b3c2afc0dcf0c377de8c1d9e18fffa278418ae91e1056e82b5b13c31fff70f0830fcdca691e18ba9bdb83c3c31fff7f70bdb842ea686e0ff70c7ffd9dc21fa7049f8294c190aae00e770c2b7411ceb7c0fb70c208dadc1b6e185fb94febadc309b57d7065b8618de081f069fb4284107d86e1871fbf183f5c308ad04d187ffd7ac20ced06ee830f4147a0e3d067182b8c1cce0d570bb1830fd0b82afc105aebb0843d3e1f05115a87f2c10560c2b0515838ac11a60ad30f698374c2fa60b29043a829cc3ee60c8b048585acc16e617f305e98c9dd81c208df3f298297b81c3a76105518210c89561f4f051ca5d841bd609eb0fdd9d36415aa3cf33c4565d86a1d24b9706c769d86130e0b870bc382bac1bd60beb06758246c15f6089b05fd821ece9b2172d056a882043f9a4bdd051c8a05473c9bd618456bd1854ac20aed0bb38235c898a09870575833ac1b3e74d9256f6958618021ef10fffa89841a8209d106e887c2418ae09570484abf0416ba1697256f85e85d84208750594896b43e0a22b50fe58234c1a6646bb050bbc984132e09a3285582e5cff960deb067d82fec188e2b210b669f6ec586e0a1338c28361be4c3099728559dccc172e402b6060689863ffeec61041fbf18617de1fff054f87c149fbdec618600a118412821f0552307d1863ffe0ba70fcb87b7c2fbe8460d230c299c9fbe0ca6c230fc1841b4e1797067b87bbc13de09df05efa3f04193df0618400bee843d021f29045482aa4158e16e70b3b827dc3fee097757e085b5c15ba1f050707bc0043f1a1e85256f82edc2f424ce90ff47ee863d46eaa1063687bf413fa0bfd04b382d5c12de091f04cfb0684117e0a5362d082c341b1a0e5f045b8337c190a092305d5831ac11a617d30fa9832cc11663277397c7168695be17a104428cadc1c460bab06358234c2fa61f530659822cc116e49eb066f821d5f001c1a18ba987e3495be17a1045b87c1410ea0b29206abe0043d0a0cdf14db8397c1c5e16b12892838c4bafe429d2f12830946701eaa18400be28419020e270b938219d5f8208a7425085d4c3f1a4adf0bd088ad43f9608d30699821d4165240d57c008231c3d0a1ea705538209c3e1a55c2c250c2b743ecdf8a18f51b34843f5a0bdd0bee87f7414ae0c6f040f85cdda143169f569085d4c3f1a4adf0bd0826d416520875206a9d365f0021e850675827ac2fd63c490faf8317c185e0aeb06f587fac3d9a1f0d0b58838c417762b21050394c44149a294f069982ccc11a60ad3062587e2c3e6a0dd50bca87c543ea9ad21ebe085cfb9a43a521048b87cbc115eafc1055782b759001a521840085bc53c421681066882b443e2e0a9757e08339c15ba22b5066b87f2c3f1a08d3256f834cc2f425311043abe00488d99e21db108305411dec0010b8f8294da101b621e810a28843ede62e70586b28847fc222b505c687c141856089f2f2987c7b94432b551ff062887984262e7225f82c341b1ac221056e82adb8443ac21668085b7c1652eb412343bb0869d0e22b4d610c294db001cc218400838541a2a94210ba988adb2843a4210fc688adb48434adf0bd088adc106e0875059493c6ce9b2f8010f428f1242dded5810677740875f821f6f67e0820dc10eaf8010f8285bbc19deaa410f8694d535f83a7c173e073f06110a97c0c7e0d23fc14a68740dbe0c5dbced0dd7c18529b34032f830a53752079f063f22dbc0d3e0c30043de20a41054487b1ccefddbc1860087bc43ffedcc10fc98294c18ca26550535879ac11a61ed3053985b4c1856e9c106a0823441112174704f38315c1aae08d7056ba97043f1a40fed2e0c5a5cdfbe74dec2e0c268c19c60ae306338395c920de9c18fffac7042f4e08570b7b9ce4363830b292d74a5b041c4e172706d38319c1ace1f6712c48229df0021f8d046387a9c95be0aa70f86977fb2d8308ad5d60833b41cae1e9f301f87cfb7583f2c1656082c3481fe1f8d3e1f72b06ffbe0d1f307f7cb06122e1f170bcb85d5c19ae0a970fc6821d5f0025d6f27da773063ffe94c1046885e5c10ae0a97043aa8d043e0a0ce6ca60c30043de21fff5fa0835041112174704f38315c1aae16970573b430415ae1f8d486074306190aea40c860d2b7c2f421f055d2070306132e78530f8682e5b7e8309a30fffb5d0419c60c3f0f4f821d546821f050f9b75d07b6820da7067b827bc2fbe8741864f834dd9a0248feeda0ead04120aa340f5a0c7c15c001ab418f5a98b0c120a1fff5520ba9042dee087504bb68d07da82d5410b73821dc1beebc41668085b5bda8308010f808389c18cebc4166808231baa8385410f8b822bc183eea415e20615063ffefe410586a0004a6eab48175208245c10ae0e570babbe0041b2e1e9718058ae9c2f4a9800ff20c7ffdac820917042b8395c2eaebe815a4092b7cfd7e0ce6eb20c7ffdd482aa41061f87cdc136a73e75d20c26d48c3a4cb32b5f7a90610469480d520e9a057d02d2410b9485b1d6001d2418fffaf1041c4e08770f9785ebc1ade8180de20c7ffd08820e3f0bd385bdc1bde0bef394e824fd00024a9d058692b7c2f42d000c220c2ca550820c150b93859dc1a3e8180d420e5e041ace080f070f832fd0002175305869d30c2f420d9f3a6c832dc19d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa530642830e415babf00ca48c7ffd2e22f8910b7ea6444147df8918fffbbc44107e17a706f7830e55f820a9f056e88ad4127e0c2b0bc687b4c2ebe085f059b85acc3e0a28513f297bc47ea220c3942308367c196e1f8d6be0832fb2e231fff06ee87fbc167e0c3f061cabf043d3e1f8d37297ac47ca22b3110ff782cfd42221f36d988f8c45a6231e770607a7783c623fd11044b87d5d42220ae6fe88c7ffd5a220a3f06f7a8444166dad11da8882d9dd2220cc6fa88c387d3221b511cc8885bf5d2220cb6f288c7ffc16c217470b6385e9c18ce0d674c88c30e508c1e9118fffa84443e4e08970f3b87bbc1bde1fef070fba04342230c010f78bb784140a0de54ef0b30441a82088904ab8355c2de2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x172f06d782ebc3f5e086f0b37879bc195e0c395f488294c15ba17d731dbbe0043d5e088d04da8ff5b7d230b6f0fc685d4c95be17d731db992ec9e35f691f588a5a442d8ed310cb48c30043de21fff79488290415121f270fd38399cacfe0ca70fc682b7411cdf291860087bc43ffe949106a0822242e8e0897062b8255c3eae16970fc682b5c15ce) (ReplayFast.packedGroup 1 0xfffa8e442e521ec704f387edc2dee0df70407a6443472316f10fffa364411a208090fa387b9c10ae0e570baba64431b231fff7b4883614144e0927068b831dc165e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 65, 72, 77, 79, 90, 99, 113, 145, 152, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 72 ||| pos 76 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h65, h72, h77, h79, h90, h99, h113, h145, h152, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b32 b36 b38 b39 b45 b49 b56 b72 b76 b84 b96 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)

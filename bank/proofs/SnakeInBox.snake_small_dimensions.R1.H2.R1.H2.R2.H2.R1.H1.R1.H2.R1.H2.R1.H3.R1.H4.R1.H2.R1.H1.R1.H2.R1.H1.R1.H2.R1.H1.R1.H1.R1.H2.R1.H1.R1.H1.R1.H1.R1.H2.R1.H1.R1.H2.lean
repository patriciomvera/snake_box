import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(22,false,true),(49,true,false),(31,false,true),(61,true,false),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(22,false,false),(49,true,false),(31,false,true),(61,true,false),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939850883) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25839664226311)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 97316510998665)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 29139809902597) (leaf 29140078338053))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 31338833158153))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 96218744414351) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412517)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 101717107859607) (leaf 135802102669463)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 119311039013061) (leaf 128107668971721)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61029271330887) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007239381) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 119311441748119) (leaf 118211661586583))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555702301) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332287299617))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129722695729) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 112434676543674628493180980) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 66528440393833) (leaf 66527500640313)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833459))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473273) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4538831) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4424193) (leaf 4489729))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 39033669476355) (.fork (leaf 119691183188135269071143044) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 122108149311589196837830788) (leaf 47830836371463))) (.fork (leaf 118209782210711) (.fork (leaf 103914386186381) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 125906229436549)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 56628003282983)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 57727112241189) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 33538124898317)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 34637770743847) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134200063987519584241811612) (leaf 35738356146207))) (.fork (leaf 124808731320451) (.fork (leaf 56630687883271) (leaf 110514274869385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 139035177109791426989342860)) (.fork (leaf 122609573945543) (.fork (leaf 139639123456720932223631502) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 122610110881943) (.fork (leaf 122609976631447) (leaf 142662397308512430458470552))) (.fork (leaf 15369789635) (.fork (leaf 15504007363) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 108203214782563847118569510) (leaf 135805190037671)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 62129722695761) (leaf 69826975162455))) (.fork (leaf 69826975031351) (.fork (leaf 4243715) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4211047) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4440469) (.fork (leaf 4555175) (leaf 4522421))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4538823)) (.fork (leaf 4506059) (.fork (leaf 4473299) (leaf 4424153)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 95668786282536) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 15772057652)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 15772074038) (leaf 37716295688))) (.fork (leaf 37850546188) (.fork (leaf 38387613732) (leaf 39193231434)))))) (.fork (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 44297167421))) (.fork (leaf 5489301) (.fork (leaf 5571231) (leaf 5653161))))) (.fork (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.holeEC 0 (by decide))⟩⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1cb80cba1a5d052e012ec38b818ba045d042e002ee1f9c0f9d03ce86e702e76039c1d9d06ce816702677806707a741d3a069c1a9d82a700a74393a0c9c049dc1138013a1f1d078e038ec3638163a031d0e8e068ef814702474023a1e1c0e1d818702874043a1c1c0c1dc0838103a001d0ff607f6c0fd837da0bed01f60ef6f06f602f6827b403d83ddb0776037686bb415d805db873b033b409da08ec00ed87db03db40eda1b6c0b6df80db075b41ada056c096d805b079b41cda066c1a6dc14d804da1c6d06360236c10d800da1fad07d603d6f0dd605d680eb43b581b5b02d604d6806b43d581d5b81ab06ab4155a02ac1cad832b012b4115a00ac1f2df0796039686cb41658065b0e960696814b41258025b878b038b40c5a1a2c0a2d808b070b4185a042c082de002c1fcd07e681f306f360bcc03cd0ee683730173704e600e687b341d980d9b0d66056680b343998199bf813302334019a1f4c0f4d81d306d34169a034c1d4dc1a980a9a094d00a60f26c1c980c9a1a4d05260126f0e260626811341098009b0fc607c681e343718171b80e3076341b1a058c098d806307a341d1a068c1a8df05460146872341918091b0446004687c341e180e1b86c302c34061a1d0c0d0d814302434021a1e0c0e0de060c0a0d0106870303036040c080d000687fd03fd703fa0dfa82fd407e83beb06fa02fa827d403e83debf077a037a86bd415e805eb0e7a067a813d411e801eb87dd03dd40eea1b740b7580dd075d41aea05740975e01741e75073a819d069d60a7402750e3a831d011d7043a003a87ed41f680f6b0dda05da80ed43b681b6be05b409b500da87ad03ad606b41ab5055a80ad072d7065a025a822d401683e6b079a039a86cd41668066bc3a681a6a0535049a009ac3c681c6a06350d1a051ae02341c35061a810d020d600341fd507ea03eaff0dea05ea80f543ba81bab02ea04ea807543da81dab81b506b5415aa02d41cd583350135411aa00d41f55e0f5407550daa82d500d561d540d5502aa8255005570f2a072a8195434a814ab012a0e2a8315408a810abe00541f9507ca81e506e560b9403950eca83650165704ca00ca87a541d280d2b0d4a054a80a543928192bc0928112a00950f8a078ac0e28362a0b15018a0e8ae0d140515048a8045078560e140615050a808507057e0c140415040a800507f960fe407e50df282f900f970ef206f28179413c803cb0f72077281b9435c815cbc05c839ca0ce502720472c01c83eca0f6503b20db2e0b6403650eb2835901596096401650f32839901997c34c814ca02650e320632c08c810ca00650fd207d2e07a41ba505d280e9076960da405a504d2806907a9783a901a94354a0aa402a5872903294094a08a400a5c3e481e4a07250d920592c06483a4a0d2502920492fe01241e25071281890289602241c25061281090209700120fe283f140f88378b05e201e2877141b880b8bc1388038a1ec507620362c3588158a02c50e620662e04c408c5006287d103d1607441b4505a280d107517c1a880a8a094500a20f22c1c880c8a1a4505220122e1c440c4502228211001161f840f8503c286e102e1780e1076141b0a05840985806107a141d0a06841a85c1508050a1c8506420242c1108010a1f0507820382fc3608160a03050e820682c0a08120a01050f020702e06040a05010287010301604040805000287fe03fe781fe06fe417f203f81df9837e017e413f201f81ef9c1df00df21af9057c017cc39f019f204f9047c007cf87de03de40ef21b780b7980de075e41af205780979c02f03cf20e79033c0d3cc14f004f21c79063c023cf043c003c87ee41f700f730ddc05dc80ee43b701b73816e026e403721eb80eb981ae06ae415700573fe1cb80cb9025c822e002e61f380f39039c86ce02ce7019c0e9c834e40a701273009c0f1c838e40c703473c147004721c39061c021cc107000721fd907ec03ece1bd80bd901ec87760376605d809d900ec87b603b67c0db035b20ad9016c0e6cc19b009b208d9006c0face0f5807590dac82d600d661d580d5902ac8256005678796039640cb21a580a5980960716418b204580859c00b03f320f9903cc0dccc173007321d9906cc02ccfc133003321e99074c034cc3530153202990e4c064ce04980899004c87c603c6607181b19058c80c607467834601464123201181e19838601864143202181c19c183008320819000c0ff4c1fd00fd21be905f401f4f877a037a40bd209e801e987ba03ba40dd21ae80ae9c05d039d20ce902740474c01d03ed20f6903b40db4f05b401b4875a41ad00ad304b400b4879a41cd00cd3869a029a404d21c680c69811a021a400d21fa80fa9fc0f5037520ba901d40ed4c1b500b5209a900d40f54e0ea806a90d5482aa00aa61ca80ca90254822a002a787ca03ca40e521b280b2980ca074a41a5205280929c02503c520e2903140514c045038520c2902140414f800a07f241f9207c81bc982f200f243b920dc805c9c139003921ec907640364c3590159202c90e640664f02640464803243e901e9303a40da482d2406903a93835201524129201481e4983920192434920a480249f87120312408920848004987e203e240f121b880b89c07103b120d8902c404c4c03103d120e8903440d44f0544014487224191009130444004487c241e100e1386c202c2406121d080d0981420242402121e080e09f03040504808243810181302040404800243fe01fe381fc06fc417e203f01df1837c017c413e201f01ef1e0ef006f10d7882bc00bc61cf00cf10278823c003c70fb807b881dc436e016e301b80eb8835c015c7f825c005c43ce20e700671869c029c404e21c700c71c08e010e200710fd807d8c0f6037620bb101d80ed8f06d802d8826c403603d630758035886ac415600563872c032c4096208b000b187cc03cc40e621b300b31f01980e98834c40a60126300980f18838c40c603463828c008c438620c300431820c000c43fa20fd007d1e1bd00bd101e887740374605d009d100e887b403b4703680d6882b4405a039a3066802688234401a03ea3f07a803a886d4416a006a30ea806a88154412a002a38794039440ca21a500a5180940714418a204500851e00501f9107c881e406e460b9003910ec883640164704c800c887a441d200d230d48054880a4439201923e04900891004887c403c4607101b11058880c407447068802888244402203c23070803088284404203823c18200822081100080ff0c1fc00fc21be105f001f0e1de00de102f08278007861ee00ee103700d70fe0ae002e10e7083380138608e000e10fb083d801d870db005b080d843ac01ac302b004b0805843cc01cc3c0cc034c20a6101300e30c18c008c2086100300fd0e0fa007a10dd082e800e861da00da102d0826800687c3d401d4206a10d500550c054039420ca102500450e00a01f21079081c806c860b2003210e908348014878248004843c420e20062182880088438420c200421c104000421fc107e003e0c3780178203c10ee006e0fc0b80138201c10f600760c0d8035820ac101600e60e0cc004c10460803007d060f4007410da082d000d078750035040a82094001418790039040c821a400a41c048038820c4102200420c00803f020f8103c00dc0f82e000e043b020d8005818260006043d020e800681c3500150202810e400640c0900110200810f800780f03800d8082c0406003a03068002808240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c10f204ec66120a0853198cc2eac46330a8b0f6d4f46618021f030441880444dd224190f6c827642db21e4105a18287c157617c30b5d82bec2f921f711a0cc245474d124198441837e42df2172316f48796c15160d6b1db482ae417920a9f04848285470212de99db48e7a412120bc89cf4c2ae4153e0a151c088fda45dd3096b1b74c322c107526e98600820a42cce096705b385aec17760c7b06bd82bec2ff6087b1cf0483a613e22ee09fb4c7c0c1706083d0419822ca76d30c01044182bec2df61efb0b5d826ec17760abb06fd8599c2cf6177b0f2082d0c118632109d34c9b842cd632698645889a62cb60b829e34c300410520883061085e04691230a9145482b143ede16b90fe885be413f21eb104ec82544160a3ca90b5d82bec179216890f3482fec2ff609bb05dd8791c12ce0b451154c248c16853ca98414837ec2c8e24a98f34878d4128928a98fe8880a261530c0104148220c1af60b7b0bbd85aec13760bbb06fd85c1c3df60bc90be4824243d420d890b4487dc42df209f9054f879a419860df1050f858e43fca26e10619859ac2cca0c8b04b5480a63e0608830bd887ac41b222e490b5c85be413f20d5906618cb243ede0e0505d582a2c3db61f93186085d7c17060a9d0ff18237a65930b050b6c8287c46921edb0545879ac3e06088305c1896242f861f7105a185f242cce33498b5d82bea46931f03044187e4c17c60b830be182d0c3cce0b4504dd8791a5c9308010b2d82d6c19160b8b06d5859ac2db60d8b0fc982e0417c63989046f82a742ebe30c10fb785ae4100216f90b6c8287c4b120b411ac4c20f457a12589848a89b8273131f1306fe82db42d7216f906ac838143ede0b51058282674168a09a70b5d8591a69130c871da08e2262d760dfa9444c300411060ac50fb78804472121e41043d831ec16ce2c3106fc827e413b225098f5c82d0a721308290b5c87f4413f21eb11618825442cce09670b5d82eec15f617fb1604c2f24681316890f34490267a221f029c04c59443ca21f6f0baf82b1461812ff18600835ec2ef636810b5d82eec157616670f7d85a1c58620bc90be4827e42f821ea10f204bbc676422c210f2049bc63fba351119d882b141b6a1eb50fb78a5c4163a171d0f8e8dc4411be175f06af835ec2ef60b511b4085aec17761ed90b3385a1c52222c3104fc4a5c63e061f3d06af8b1c41916165b1e388586c1316163b1dd8822ca78e327d10f814b1c61036179b041d85b341606175d0459481c61afa08de9fd8c321c2df12fb186718364a6f6316bb0b338b0c277631fd305c14aec62c6208de99d8c20044162094105c08222c1b160c8b05c58292c1b56081b0b6d82d6c65621f931168894426563171d0f8e8dc4418a20d5f1b40835643db20e050fb7482c6180208831068835ec2ef616bb05dd82aec2cce16870f138790478620d1d058e87c7411be0d5f05268da0458620c2d04fc8370c44630bb905a14f0c6706225109618c220c10c61fa305a14e0c63e062bd1196887e4c13b61e8b1be8c286c4fa316cd05c682e0a57a308010b2d82d6c19160b8b06d58206c2eb616db06c587b3410a60b8104e08283415822ad187028338a65a32cd11168c7c0c7e2216cc9668c306c2c360a8b04c587f6c2c762e509068cdc443e7a0d5f112887b3410360c1b050d8586c19160a8b0f458262c2cb61fdb04ed858ec7ca31f931728c7c0c17061fc31d28c22cc166609150669489461002329105c082704141a0ac10baf8964415a22791046f8de46153a338093c8c7a341afa16cd040d8322c3c361f1b049685bb24b231eb10bd882d44153a1f6f046f838143d1a0bab0b6682a2c183532918f818222c1b160c8b05c58206c2db60b5b0b6687e4c7e23082305c14bc462db61f929b88c3474163a171d046f8ce042ebd2311855c82a7a7a231f930ff182e0a6a230da31288c7cf41abd39118b5c827e252230c010b1885ae43d621e4106bd898462d760aba9d08c7c0c2d460b829908c20a42ca208210f588d04613e224118618879a270231e39055c83194153d20118600820a4190e16870f4385aec17761fbb055d837ec2ef609fb1da08e786179217c90f20827c42ca22ee18f34858643d6126e186ac85b643e4a0a1e9970c7f2415660cbd055e8340a69c30bf10f3449386100216110f088cc042d8a24a1163082e041116168b06c58322c3d160b8b049587cac2db61fcb05ad8f28475421f1d0bd187e4c3e060b830611835e416f21615056c4b18610021f030b0887844660224a105c08222c2d160d8b064587a2c171609eb040d85b6c3f960b5b1e5087c742f461f9318608ea84170608230f068dd0275431fc90559836cc176609a89e50c7f24177e0d5f04d44928610021f030f7a827d414be1fdf1a008dd041916081a9d90c3004424217c90f7d827ec17761fbb0bbd8249c3f620bc10f164848618020dc10fe08d8863f622dc10f164e88610521fb10bd8835442fa21e689610c300477820bc90f7d827ec17761fbb0bbd8249c2f6216a10b164ef0618020ca104d088f062f62162d16e0c5dec6b830bbb0f134970618020d7b057d85ec419420bc89f60c2aec1b7616bb05dd835ec15f617fb1160c2f242f922cc1841487ec42f620ae90b0c879a26183171d04718214a7e831e9d0686878b26e831f1d0bd182b3276830c01041485a1c3d0e0bbb0fdd85dec13f60bc90be4832842d121eb10574879a26c8309fb0fdd87a1a74830c01055d8361c2c8e1e410ffc85ee43fa209449c20c5f2450830883057d85bec2d7609bb0b33859ec16860a8d04104ce06180208290bd887ec410620a311cc0c79441aa231818f20879a41b762e8185dd85fea6d03088306bd85dec2d760bbb0b3385a1c1bf216f90b918218c16852881844185acc12c61763044285fba6e030c01041482a442d221eb09980c20043f920daf0bd7859bc170209a90b458c4063d161fca9080c7f243ede0def04d44d80611061fa504d287d0c3c4a0b430fa387eec1acd3401840087f2411160bcb05c0824fc1351) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3d11868db32439b0a6105b082e025d9b0a350f344db364b1a0da3196685c54581932cd840087c0c3ede3a4d0b7c83564763208e30b8a82ed411d60ceb057585bac19160a8b0f458262c2cb6164b05d58286c1bb60b83070287e4c10460c5106a082b0419993a4d864385aec1b0e16470ffc881346eaa284d1c26c5c541769284d8f818c9a411d5204d84a282d14186a0be3054f87e4c182a338d86ed82ed4131616ea96c6c79a418623ca892c6c20043c720ab9054f83054176a08eb067582bac19160a8b0f458222c12d60bab0f658286c18ca170905c082d84119216c1046087b041c0a1ecd185a87dba461b0ac50f5a87dbc616a2c0d0f1c8da52521b082904418321c3f0e0df9064287c142e860ad505a1879a45d0209669606c83d47fea16f904ec85b6468ea3075050f4ffd6180208290f89837f4190e16870b5d82eec15761e7b06fd8591c2ef60da70f2087f443d6217b1102282d4412a2099d0f3482fb4174209090fc482a7c186608b317748599241eb08290f89837f43db216510b7c8321c150e16870b5d826ec17760dfb0b3d8211c2ef60da70f5887ec42c620c3104ce879a415aa1e8505368302410413475844182d0c614a3eb4943ac5aec1af53075840087c0c2f860b830b2d82d6c19160b8b0565859ac10360d8b12c482bc417020a610b6687c843e913eb584148220c168625150f338259c3fa209bb05dd87ac43c8e17fb04a882c14495130b58400830043e061f1306fe82a8c3d460b830b2d8796c16b60c8b054582e2c1596179b06b58362c2e0617bd166a827e4190e0a870b4385aec13760bbb055d879ec1bf61647050385dec1b4e31d50f20830843fa20b810f5885ec4408a0b6105a887d24133a09091f624c7561002082904a08594417021eb10530830c411921e690fb88831259ab3811055c82224153d38d584a48f1e43fba26150f1c8368c70a937558568858c411be1fe304c687e4c2db61edb04ed8322c15161e8b0f0d87c6c17560a1b0f7682334125a08ad06568341244ab0d910f288b594701134558b6d8214a48ab331906824e15615720a9f050a8cce45e293f958ba182d0a5f2b0c01044187c4c2d721eb90f2082aec2d760d7b064387e1c3ece1eb106fc8318c2c8a174306424da5615723095054f4ea5610520d7b05bd85aec13760dfb0423892563cd20ad50f824a2563fe20820984acbc541916083b129c4bc563e06096b0b2d82994562b083305c14cc562cd617db041d87c946a2b0cd3065949456180208830f6c82764422b1e411f0ac2d0c5c2b087b063d82d9a4c2b0801060087c0c11060da31cf282b143d6a1f6f1b1287b6413b216d9050f89be44de23e7905a0897e44dc21e410b3587f446c0a0c8b1abc4e7967e8a0c8b04458786c3e36165b1f9287dbc774a16f9064385a1c2d760bbb055d837ec1b0e16470bbd8369c3ff231650f5882d1479520d9105f1835443f262d658baf87b6c11c60a8b05d58341262cb08010600820a43e260dfd056887f442c620c310f208237c3cd20941052882e043f620d8d04ce87cb4450a092d05f187bb2774b1f0306ac8ec6411c60b830baf85f0c5d4a0a8b0f6d87e4c3fc62bb11d524ba961002164b05d58ea12754b088305f187f8c450a08df04fc82a74198617b105a18c2961af616bb0b334fc9610020c0104418d8943db209d90b6c8287c4df226f105c082d044bf21e410fe88d814168617c317024d896180208290f89837f42df20c87054385a1c2d7609bb05dd82aec3cf60dfb0b23859ec140e177b06d38bb143c821fd10f5885ec4408a095105a8879a4133a16891f62c2fb417412ec58600820a43e260dfd0b288c8443d621fb10fe0858c41862099d0f34831b4418b0ad504f44fd16180208290525836ac2cd616db0fc98214c17c61f6314c28ee142df20c87054385a1c2d7609bb05dd82aec1bf61647042385dec408a1fd10618879043cd238091822c2b543d092045841487ac43e8a095113c2c78d43cd13b85840087b6413b216d9050f89be44de23e7905a089622530b08010fb78c3042ebe22850b7c83564750b0e0514bc8280418a122858600820a42d660c87054385aec13760abb06fd8361c2c8e1fe7050387fe41a8a0b450f1a85ed4126a1fd10f3485dcc3c820a5104f8879f413d12e05913487c0a6c0b08290f89837f42cce1e6704b385aec13760bbb06bd8321c134e1f6704bd85fec3d6217b104fc8254416a21e6904ce85a241742094d0631497e63e060883043d831ec16ce0b430be18d0626df30c8b0b2d49be610020c010f818220c18420a010f20821ec18f60b6705a185f0c122a0b830b2d8322c3e96166b0b7889b8266f30cb304528f5e618760a8b0f354d5e62cb60b431cbcc5f0c17052979840089bc41a823e79840082e0419c2267984458322c2f152a7987028241411c60c509e3cc7c0c49720aa30f5182e0c2cb60c8b0525836ac2cd637b995dc89ee613f23bb99a448d762577316b904008220c6bb23c3906fc835643d720ab905a182a7c13b20bd90fb78287c158a0e05048287f9411c61f2504608314249733c691e8c87dbc158a34d91aec85be43c72163d1c9c8596c66730c8b041d82ae4153e0a15129cc30cc116539398f818ef641706096b064585b6c10760ab90fc982a7c3f860a1504594f0e6180208290b338259c16ce16bb05dd831ec1af60afb0bfd821ec65b13bd98f8182e0c15720a9f04198285414c935d98600820a4190e16870f4385aec17761fbb055d837ec2ef609fb196cc7904179217c906e0883a269b30c010f818220c1ab23b19047185d7c493227990f1c87ae4168617d905ec87904143e0abb1f6085aec153a0afb046f82f242f9209090fb88c16417061fe30fc985b6c15720c8b054f825ac3fca0c64982cc596c1916166b0f9287f9446212799840087c0c1106269905a185f0c1706165b06458292c1b560e050628828041a8235889b4cc321c13f1269986008220c2fb20cc30f20827e4157634998b5d8321a49330c010b3382d9c2d760c7b057d821ec2f92) (ReplayFast.packedGroup 6 0xbc89f99c30041052088304848fd4c5da617c917c985aec1af61f870ff8879043d760dbb043d826ec17760c7b0f2385fec16ce0b430ba18330c473a0a9f05e28fb043d3a169d0baf8237c777a0c6512d185ce42c320cb11f3e879a43ede16e90f424974e11160d8b064582e2c2db60b5b12044bb4e180208831369c2bec2df616bb04dd82aec2cce167b0f2082d0c635a0cc304618be4c10413f538600820a411060d1d0b8e85d7c78a60afb0b7d89e4c2d7609bb0b0c82aec1bf616670b3d8814c3c821e6905a182c3413e20cc304104f14e2f922f930b5d835ec178a37109429c5d0c11860d6c9029c30047302082897c9c300415762c8293c9c300415f61efb0b5d82eec1576177b0f208c6b413613993858a89a4c1a3a0b1d046f820c4178a27129349c7f44178a32929549c222c17013293938985a74179a08df1dde8fc4c71270bc905d082bec2d761e7a9f89c24241b122843054f49c4e1802088312e085ec42d76177b0b3382eec16861efb0f138230c179209a104164b84e1802082904128bfc45862166704b38f0e42d760bbb0bc082bec4b8217fb144482f243d3a1fd10b4485d7c3d6239630f3448f8e5e4625e306d7820944f7125e384148220c2d8a3a63054f8362417920afb0f7d827ec2d760bbb0fdd879ec1bf609070b638299c2cce177b049382d0c7e82175f05d187f4417420a4d0b268c58c3cd2396305e287ac272c70d9104a88f77262c716b306fe828d416320de5058587bf274c70815183182f2412120ba305e28b0841a3a169d1c218237a60c70883057d827ec2d761fbb0b338249c16863f410baf85c741746170d19514968e3e06173905c18f9f4178a165b0fb78322c408a16db05f187e4a65471f030f1685a7411be2a230619830f414ca08b30b9c8c9a410752f2386008220c178a3bb91e1c827e416860daf0b6282c547e861e4104a08ec84111a0d1d0f4e85a742ebe2423046f4a88e3e060d6b1dde82a2c13461e5b05c14908e17463bbd1b6182a7c5b861efb05dd85dec7b861f6f04718ec641ab2259c9ee1c30e441792dc39f818f8f41bf60bfb0b5d826ec144e082705a6828b26d8708011261831945e2a0c8b0bc587cac16f2162105704930e10021f030b9c82ce44d0520c385c58362a7e870abb0f5d836ec2f763ec10b5d826ec17761fbb068e85a7415f61f8705138791c3d8e082704f385fec170e1f47046f82f242f920909182182a7c174638439dde8a10e186616649821c20a4110616b30f898f8f43d120b4d0f34828b415d20df10b748370c2d8616250f4287fe4186a0d450b728342c2e25268385c08ea0e1b160b8b05ad82e0a450738890f344f20e3c7234829641c7fc43c81348385e28b2741b5e16c5058a82e8c66053f03841482f242f921e8904f8879a256070afb05e44cc0e79ba0c8f133e835ec16f6177b0b5d826ec17760abb06fd8241c3e0e0b470b6387f1c17ce167b0f7d8789c18020883177e85c8c4d3a0cc304618aff41792239d0f50821e257fb0c01041487f742e7a297d054f85ee43c8231ad061a8208468222f7c977ec7cf418020829044182f242f921ea10f208ec843f8209f10b4e828b43cd20ca304c482d325efb08290b5982b242fe209f10b12879a43dca0b190585858ca4afb0b79122e825e252fb0c3318bec29945dd208b29f3ec7c0c618232690b6d499f66e223b5d16ee82de412f20d591ade8e5b41002169d046f8d9742c423bbd063287ee4153d27bd864585b6a777b096b06b58322c151616db0f2d890226b7b08010441890f43d3a169d0baf8237c6cba0a2104908d8f43ede1f3d1e1c82d0c18022b3d0f2082234417a30bd8ff885f22417b0afb0b7d85aec13760dfb0b3d8c842567b0abb0f5d836ec2d7609bb05dd82bec110e17fb043c87cf447393e3d8bc485cf41791363d8f818c3042db60c8b0f8d8596c17061fe306be837b2487b08290bd887ec45b5a0d9106dd82eec2ff60c310f348354412a223dd8baf8f776573a1f6e96eec7c0c3e560cab1ceec322c3d16165b04ed87e4c75ba0b829b6ec7a744dbb0b510fd84eb763fc608df196ec5a7445bb16310bd84f37610020c9905da823ac15d60c8b0f458222c19560b791baec31841ac20b809daec300418420aa10bd885a7411be355d9b2e825e43e560cab064587a2c2cb609db12044d9761002385d12048596c16b60c8b05c587cac1b16279c922ec5d041701385d840085b6c13b60c8b0f458222c1956279d85c085d0416f12b9d8471891546181239d841482f242f921e891a704967644aa0b59050f85fc42f9208210b7d826ec2cf5269d844187c4c16860a63114ec599c2d761f66964ec300411062a2d180e823e42e462c311b408599c16ce37110b5d831ec10f6321d170e82b143ede16b90f20859443d620c310b228a4325c3b2dad0fe685ae47d5a3c3906474c8763d6a1715050a8b6b4191e0a9f0fe6826e47871301d9f968c3b4122a0a1f19f6837e4479a171506474cfb61ab225ed0b5d835ec6e22316c92f6c220c157616671b7682d0c1b720a15054f4dbb6180217d905ec87904143e09b90ff282a7a59db0c8b0bcd4d3b61916098b0b2d8376c481130ed9dd68356440da0c8f1a368dc443d7216b9128a87dbc763208e30baf87a7472db2dad0f9e8fb0262db08830b6c82f643ede3b19047185d7c3d721e9d05a18b8545b592c6d863d821ea68db1f3d17f8491b617b20dd91436c2d0c17721e409036c3264176a08eb06458bc5446213bad9b40837e46e2223cd1f568323a5b5b0c010bd887ec415421e4118d6c594444aa1f6e9f56c7c0c1932093d05da823ac15d616eb064587a2c1316165b051d8376c515b0b83045987f0c3f253f2d8600820a4158a1f6f0b5c87ae44a2a368106fc8321c150e16bb04dd82aec1bf608470f20859443d620c310b2289252545b0ab9054f8285474221e5b0545835ac18660a649416c27e45f9a33cc9016c790414a21e6897e6c3264709a08eb1de6c322c2cb63a1099e6c323c479b1f3d1ddc4f7361abe1f1d1c6a8323c1932))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b05c5825a42f360c2b04d4823f416053e87850985f54188936879943820a24d0f082905a882544650f1e7f0faf879a2790f1f7f066f829fc1b7e38879b458db72510f1e9d0fd84c21e3f922c9b05594fc1e137e17bf05af89c1e6d1637909d83c30041bf617fb0b5d82eec190e0dbb19dd4941e2e060b0305be8c81a620f1f19044c8326468020c8b0bc58206c19c20ccc9903cdaec3e3230ea9e03c2acc5d7616da9a03ce7cc160524078f0987ecc15b60a8b069d4801e1a8208509ffdc28943e492ffb8b6d8376c1916098b05e58316c73e617029efdcc9a42f352dfb8fde883aa6bf7163106df497ee1b6a39f31fbd87e4a63f70b030b818fbee16fa36ba977dc24641a9a091c937dc34742e3a0db10bd882d443ebe368a967dc322c159534fb8fe482acc172a1f95042a8a8b460393f7b93de82f2a5ef72ced05814ddee43760b030b81823f46d75337b84a8879a246f717490464858841701357b8600835ec2ef616bb05dd82aec2d0e33ba973dc220c4a2a0b4306fc8d2642ccd327b8bcd85b6c1a061f6d0bc94d1ee1566247b939d85e4a70f70b0504a24a1ee1bf209f90f5c894527f77160d04d64beee1222083e9bddce844127a165b167685c0a67772ff30f2048eee3c8217d905a14b6ee122208f69addcda2c3d6125bb848885844131d29bb8f4a82254111d21bb855985e6c5d770c8b1e9d4daee3f920ab30fde8b3aa557709a91a5d87f2a4577160d06d64f2ee3f7e1e9d169d4d2ee3d16095b1d084e2ee1916233a945dc35f41a0530bb843082e0241770a8b044d4fcee1a960d30979dc2acc6e771f93139dc304c3f653b3b8fe485c0c66771769046448cee15663d3b849d87eca5a773b2b16358b36c16ea17750fda8ef6c109e0c99191d8814c5c160c310bd84c8ee180217811c1d87f744d1639eb047f4e0ee1aa231eb1e2d830042d42279b143a85ec24fb70a3d14f54ef6e18021e95064a824343e7a2adb0b5d87c1c2c8e3adb0bc08bb6c63d6082c976dc30042d420d5113cd4eb6e10f20d44956dc7c4c144e1f6715354f36e43e639f2966dc826c56b6084e926dce7cc17961fcb06158322c3d160b8b0b6d8256c3e7635aa95adc7cf41802082905cc879441aa20bc51f60879044b8216bb06fd879a4744216890bbd82f2417761efa912dc24343c593c5b8486820b258b70c0104148289c124e16bb0fdd82aec1bf609fb1604879024f370c010414837f415760dfb04838299c3c821e6904d085934149a1efd058c4fa6e1116168b06c58322c3d160b8b0b6d82cec16b63cf2964dc5df416fa2cea924dc78b42f920927184dc7eec13f5209b864c8e06c6e352f1b907582c0a6e373b1b05a885fba76372c1b118d8f7ac12dd231b8f8182acc1a2a24cb064587cac11d616db0bbc82de410a61f9306118281417060bb504ad8302c64d52c1b9ef58902a68370a2713088790270373deb04b78a3ac1116168b06c58322c3d160b8b0b6d82cec16b62d4a9ef5c20944d1608ff049e8e7ae4f5629eb86be82c0a63d70c0105138789c2d760bbb055d837ec2ef63a210f2048bae11fa1f7d1675c26a43f660c2b05c587cea51d7375d04004c3ae2efa0b029075c7f2415660bcb049d884ac13513b6b840087e843cc20b8091b5cd0243c813d6b8f938b5ae7112368a9ab5c20a43e7a082d1f358c5ae2d3209990f344f9ae18020bc90be48268459053a6b860582ed254d70a630f164c9ae3d160b3b0fd94f1ae10161fb29635ceaac4315346b84dd85bea48d708b31c35c2fcc3f65286b8423826ec150d206b8bcd8322c2cb62173159549eae2f360c5b06458262c2cb6093b06ed8d6ae74223cf292d5c5a1c13f139ab96108e02a5357179b062d8322c1316165b049d8376c79e53aab8f938229c2d7609bb06fd82dec6d160bc50fd84e2ae1be217c89455c7d242fd20b029055c30041bf209f906ec826e43c813b2b8bd08f8aa56571f03042d8316c3d16098b1a95c32ac1bb6392b85bc87e4c18460b829095c33f43f653e2b860087f243c22091105f083044109e096f0f20832641a2a0abb0f5d85aec13760b070fc387c9c3c8e354b0bf78862c15621f311029837a4659621730b2d8256c19161e8b047587f2c1352175505da87b542e8932cb92658322c3e560b790f1c82d12499708010f818222c2cb6093b1e798276c3d160cab0bbc82de42eb20b811ea5c7ce417052d4b90b98f3ca6a970b510fe283214150a08d5051c4852e1a3a0b1d0b8e87c7411fe097f0fdf8be2c178a268a9e25c26a411e208c89a25ccd242f91244b8486830b270971e4104188c12e149a0a1c9025c284c3f653f8b8f9e82f225f170c01048882f8418221e410f5d826ec110e1e4705e2858c4168a1745061a821e24317090d04b64fa2e3e120a3d0fa44da2e411608289345c20a45e160831052682874154e16a70b5d826ec1af60bfb19c08822e3d320d990f344bc2e1802082917058ce043d320d991029879a41bf617fb0b5d82eec3e4e0dbb04b682c343c812e0b8600835ec16f616bb04dd82aec114e1e411605c2c343ca2096c9205c2e8c12dd380b86008fb0476421e409005c5a143cea0c8497f9c7b641bf137f38b3085e342d993bf38f8182acc10260a131ef9c2e0c5be71fb304ad897ce3d160b3a9cf9c7f243e32089904d4487ce17961fcb06158322c3d160b8b0b6d8256c3e763cf38f8182acc3f2624f385c185f8c3f6528f386aa82d645ee60bb49fb9c27a43cd12f73847582bac19161e8b0b2d832ac42e609789eb9c89cc13b52d739b7c823aa6ae70c8b054585aac175617f90702485ce3e0609a305c14b9ce59da165a9b39c5e6c69da0c5a9d39c335413d12a73842d822cc44e71e8b051d4f1ce3e1a08209639c376c68e7098b062d491ce147638738f458216a50e7177d04d44c1ce12f21e210bbc4fece104a0df897d9c78b42d760a2693d9c7f2415660b950bca87e5410aa1e5706ab831dc2cee0ccf0b678297c2cbe1edf04ef8377c790623e305518b84c1b5e16c51cc982c5471670c0104418fccc4da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc10f668300c3f592eef8f818abbc2e9a3aef9cbc89eca55df0d5f0b1e822cc49de0daf1a77c20947b9924ef8f8182e0c144616230b66859846ab92f6f840085e843c220d5f0b1e85b343d9a0d8d16b7c28341701356f85518b1bc7422165b06458292c1b56166b05e28368c17460d5f06d7878443e7a37b89637c7a5417460dae9237c5aec4f1d386f861e8c1ba50df1f4d0b064c1be775e1fc90559832f4157a305707014eebe761e31af19d7c7f2413520bcb06158322c171616db0f9d8d1ea635f08010480892bc17fa34f71d088214c742e16db06098322c117634af85e98582a495f3d2f06d18e8442cb62597182b8322c1c0609eb0b6d85e4c3eda3fba9197cde9c3e053d2f9b39894ba5a5f1fe104f0879024a5f0d7d07014e4be3f92228f1aa7890bc11520ca915674d8be70e61eca9317c5b8411913a2f8408837843c81322f844485d22445f0cf10f924f0be18020c1105f087902485f302f052f824fc559d302f97e7858bc60ae32e097e7caf3c2d2e0ccf1d674ef3e182a38ce95e7c7f2415662acf05ca85e543cae171505da8cd3c2dd60c8b04c58596c1bb63a1104294eb3e7aee2d169567cf5dc4fb532cf855987c6c12761fb3060987df413d938cf840087f243e060859052c8333c2c5e09a906ea8342418c9334f847585e6c512e32e1168b4d53e3e060ab305298594c1b660bb30b1b8303c5b1d364f847882e024c9f0c010441837141bf209f90f5c85ae44775344f8bcd89edc3db9384f86fd879a2509f0dd5068485992409f09bb0fdd87b1c3e8e2b8e93c7c2d1c2d8e2b8f8b1285b92671f0c01050885f843c812d8f8fe4824f42e2a1f33041d828ec19161e8b05e58216c160617031547c23f43f7a09a89147c7f243e060ab3115b832f43f7a2ef705298594c189e270f16bb8ac3a4e1f1e951cfb4ec3e69ee26f69587c7c0c15662ef705298594c3ca616370607821fc3e7a25f714fb835bc76ee179b042d8316c19161e8b04c582f2c2d360a3b06ed8ea8410a608fd0551830f43dba1f33048483224122a085f044f8945c1012351692fbc344473ef0d6f14fbc2e8c162a08531eb985cca5def2f771ebb8edda4def08010fe482a043e220c911d088cdda59ef316b04144d3de1566165b04ad8322c3d1616db059d891ea5eef0ccf052f8c15c76ef0d7d061e82c0a66ef29b7042948dde172217309ebbce4dc15652d77840087c0c78ee09f506fa8297c197e0ab306be8eadc2f360c8b0f8d824ec4e760aec9e3bc7c0c15663db70b298794c50ef0d7d041e87a34756e0add1bdbc5e6c4f6f0c8b0b4d4eede2eb21f590faa4cede3fca0d5505da4f6de156626b70b4b87cdc199e253694dbc5b6c742e0c8b060987df43e3609ec935bcc15c756f083d14f54aade3cd209bb05fd48ade766e163d06d185c0c58e608529c5bc2e647b9928b784ec82d0a616f161106b7482de16720d39041a4bcde6ce62d169b9bceee44e6f3911143d4ecde156621370b4b87cdc199e162f0f97894de5a2e393795cb85e6a526f1e9505d18593a426f3a9718eb898da5c6f1e951b1bc2e8c2f5d26378f8182acc606e0a530b298b0da786f0b591d734b0de5176085b0f45828ec187a1f32981bca15c14be093f164b82c6c2e360c8b054587e6c774e0d029eebcd1ac198d2dd785dd85dea6baf0b37068885ada73af0d27063d8261a63af080115ab8380412020b01142b87c0c156616530f29836cc17660d330b818bfec2f361f9b0bc98322c1516169b0b8d8915c5e2d2b578f8182acc6b2e0a8b06f585c6c562e2c97142b8594c3ca60db305d98303c2c1a09ad193d8322c2d360d3317fd85e4c48af1f6d0bb682b7250af28bb182bc7c0c2f360c5b06458262c2cb60ddb1b4b4ae5e19160c5b049d8262c1bb6247a9acbc7e6c517525978f8182c6c2e360c8b05458596c3db6369785c187f8c2f253a9784298376c13160c5b145d4f25e181e3aa0964bc20043e061ef506fa826b2512f1fc9055982e542f2a0bb4978bc2004135a0ac10bd64ec5e3fce1772958bc20043f921711064885eb25a2f0c3d10b34d45e6c820dc8928bc37144dcd39179e1c8b0c2522f0ab305e5830ac19160b8b0b6d87cec6e753a1785598bf9c3f66240913de824ea582f0c130fbe82f542fa61f930b0585b6c191608ba97f3c2acc2cb6095b064587a2c2db60b3b1b9d4f79e1002177904bc8788473cf176105c04a79e17e217c898f3c30041052097106b8837242e6d26e7855c827e275cf0d5504824ab9e147a0b029973c5c2c2ee522e7848885f3a79cf177b1b9382eec3d7225aa9c73cda2c12a21eb09873c3004105209510f34837ec17f617fb0b5d826ec17760c870f23836ec3c8216b91c3d87be262cf0ba306374859e16061f7d1bbd4b99e574e36dc9b33c300411063f410f16858b416860b0d0f268790268cf16e304ec837e450d608849833c220c16862e7b1e538599a6f4f1ea305c149e9e137608a69dd3c7df446752ba78bbd8dc9c6af60bbb05dc896aa6b4f088306fd85fec760e16bb05dd8321c12ce0df904fc8276444612aa785a88d6ea654f0dfb1d838f29e2d7616b91b4c4d29e1bf60bfb0b5d826ec1af61e470f58831d43e8937278441835ec2ef616bb05dd8599c2d0e27c705a14d49e18fa09f29293c5ef412fa0d029493c7c4c1bfa0d7b04d3826743f613627858187df4780d3a27979d824ec3e760c8b05c585e6c185639f314f54e09e48e60b029413cfc1c6d163c870f588b51c187a36c693e3c27641bf13bc785598786c3e36093b049687ecc182609ec92e3c7b6c1bb60a8b04c58366c18b6087d06814db1e658e08fd05818fe1c548d32c79fa382c0c3efa3b471e0388cec74220c8b0bad8fe1c5f613f47841485e6c19160bcb18234ed1e5be60ab295a3c5aec2d8d334784f485bec13760a0696a3c36d473e6254785e587f2c18560c8b0f4582e2c2db6095b0f9d8e8445e752a47841485e6c19160bcb0f0d87c6c125a09ed047e8c11e7942096912084fe1e3f92082905598304c3f660c31049d87cec3cd2) (ReplayFast.packedGroup 6 0x1fc905599db84197a0abd28e08380a9dc30b2304165db86100252a13eb082ddc1b9e0a5f0580832043fbe71c10b8c87c6411320a991a008322c3f8a0b510f0887a746dba178b0f9585b6c1af60b7b0bbd82b8410a616bb04dd82eec2ef21f63055d837ec108e1efb0f1383564e80216750f4258d8615161f5b06715f58615667fa13f30822644bf639f305e5830ac19160b8b04cd85e6c3e765161843e87ecc10160e02bf30d5b04f4c15e618fe282e6416a21e9d1b6e999861ada466193d382deaf4c31fc905598596c12761fb3383096c8416061f9b062d8296c1516098b05c58366c1bb61eeb043e87e4c11d23a6ab830c7c0c5ff61f930bf182e0aff431fc9055982e542f2a16770b6787b7c3c520d5f048693684176a0ceb0f7582a2c17160d9b052d9b68610fa1702a6d0c220c2e321fc505a8878443d3a36dd06bd82dec2ef616bb04dd82eec15760dfb042387bec3c4e356b0f16820b42cea0b23134e92a862dc60cc30f4254a86ea4256c104008222c2cb64f2130508276c3d160cab050d8f79c16f268a18f6685b34114209c105c05828610a61f933b9087a2c11b60ce2a790c8bfc100177218f81832ac17d60a1b25e05ec8612765b218fe482acc3f6620eb04058282c11d2338d0fc957486ad826d2185819eb0446757521840087c0c3dea09f504668306c14360a8b0f4587d6c13b63c7ea090c20043e061fdd0f9e82e8cd8421ef504fa8297c127e1fdf04668206c14360c8b0f4582f2c10b639f331605b0863f920ab32410832f4157a0bbf07019608640d61761216052086100269c10f8c82264fb8266c106458222c2cb67bc11bf982e042ec23c70bde0c286c59a21e8b330052f0617060c2304118c3fc3c1a08ccbee0c2acc1abe3ca112fd82f2c18560c8b05c5820ec3e76246ab4e0d07041abe71c1b160947063f363a7f062d50706a58276c10bb0881acc5814ec184e087b32ed8342c1316055b06191666c18bad85b6c78fd7ac185598202c2fe61f931eb9822caa583367f144b58b0699820b02a160c20042f36206b06459430299830b7d3fa05d30611aa16950fec8269289831fe10f585e3065ff63a26ac60c220c2d660d530ba987972a183166115495830610fa0c8b04cd5fd06780e233b04298322c2eb60ce2aba0cb1b43c816741854e82d4417617b418ff08bb12b68338bb040d5ad061916088b1db55cd06193a1e2ca9a0c7c1c2c8e08790fa25f50610021f030559965043f321f2f0bbc87eccc2021f2aaca0c7c0c1566764105bc87cac15560c8b04c5824ec2c7664810fd95d90610021fc90f8182acc1846178533c085de43e5608ab064582a2c17960b2b0b558786c3e360cdb049d82eac3eb61e130fd99be0475420dd5060c87fa4197208a125405be063f921fbd0fb49f80419c56781840087f243e060ab33e408294c2ca6418138c09260413521fbd1f3f8322c11160b810bac8338c3eb60a8b061d85cca9303428105e55c6061baa0cb9214082caa830308010fe48228416425281060c8f9fc19161e1b0f8d8336c3c264a818b7682ab412595281905b85dac85030c8b1f3f5f2063e063df305595b2063d16095aa640c7d246c5e0b02aa40c21441759648185298594c2e6578818f4e87844d10317c90fd89c2065bae1efaa840c20043f920c71053883524166d6f0186008fb042f620d7b0bbd85aec17760dfb0f7d92c0617923f0306c487902c6031e110fbb50c0610021f030b6d8276c19161e8b0b2d832ac17061f990bbc5640611d2087cb480c5aec13760dfb05038fdcac2030c8b049d504063c221fdebf00c5de41c0a0cab0bfc87a2c170a660184ed87e4a8c030dd50b325e806180208290be482f243fe20bf104c482e2463017c018be482f243fe20bf111b55d006121a356aaa00cd13c160564018b44878c4163178018400827743cca08a10fc65c00610520d7b0bbd85aec17760dfb0f7d8e2ac3cd13bff8fc9823b42d9933ff8fb882024194a089e96ffc20042e622377059887ab4170216d10f0985e4a5dff0d3905c04dbfe3c260bb5069c885fa55ff16fd058c4cbfe1916088a917fc598473cd3cff903f87b3259ff08010ba08336249ff08a5065285b0419b130ff840082de42e82097897bfc200417020ad913df4edfe2d2a1733044f820ec14760c8b0f4582f2c15d63aa105aa82ed242ff3bb705c04f9fe10761732973fc87347675367f867585bac74ff0a8b04c587d6c1bb63c7f86718214a58ff093d1c1387cca48ff1ff906a24e1fe1036179b0466881fe2d5a17029fdfc5c8417012fbf8424879026f7f0ba10f2049efe60e608009ddfce4bc2e321f19044c83264153208b50b5a826d4567e08530b6d8322c17963abf0b1b8f25a757f0801165f82a042d020c371ccf4b2fe517e1f370667858bc73e528bf840089cfc12ee0a5f0580832046801273f9ecf87b7c733d2b3f8fe482acc15463c3f06ca87e5410aa1e5706ab859dc199e16cf052f8597c15be1edf04ef8377c6ade0c8e9e1fc20043e062adf06c087e6418b216970f9b858bc3e5e0d011cf982f2c19160a4b06d5827ac1636179b0b6d824142f26085106098daec2f5a1fad0fb68a1bc1c052adf84008ed7c2eae0977049f832fc16020c811a008322c163616db164b85e4c182636ba9dafc8d7c186e16371ccf48d7e3e060ab31ecf8294c2ca60953049b8303c2c1e0caf05ef85afc17fe0c4f1d5089c3c179617cb064582a2c10760d6b05e282e8c1ade16111dcf8eee43fba1f329dcfc27e44a2e1e3911cfc299410bd3d9f9ccf87fdc2dfe33ae92cfc322c1795399f974f878dc141e0ddf06ff8ceba5d3f08010fe482acc70de1ea906ca87e5410aa1e5706ab831dc2cee16cf0b2f82b7c191e356f04298eef44ba616db0f6d8276c19160a8b0f458596c3cd6171b06558286c1476281f0f4a832542d2a0daf054f8287c77de2c1f9b6187d642ef20b410f924a07e403e1f3d13f74807e1abe3bef06d78584469dd27ef97b78bbba77df08010f818f79c4bde0b810b308f52c16f125ef840085d84141a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bc70fe78de44185d7dc986d582eac19160a8b0fcd937c2ab9359c90559597261566090f0b47967264f566888b4e4c20043e060ab30b8a90524d59209f505fa96b241916169b244499b2615ba46c985e988ceaf5934889055956b26a5920ab2b564c2accc5920c8b2964c5e6cd11162c9840087c0c17961e2b0bf585a6c2cb63a110fcc831641a0208812ea4937c43f920ab30fcd8216c15161e8b05d58212c2dc21fb305be82f4c869209a9058487f5414320ddd0f6887e32869317550bc883812ba931fc93c7882c241352175526f887e6c10b60a8b0f4582eac3d960e0506b482322829308010fe487c0c3d0209810638829c4170644490ba45e92610021fc90f8185e84c312738934249e1243d0209810638829c4166e0b8305a49112659f6165abc24dc124b09309110fef5a1261932091104c75c126c092091105e7581263f921f0305c189eac2cb6095b05818322c3d1625bb0bbe82b2c3f9617152fb85ce263f921f03058785adc2c9e17af064c85c54170627ab3c788596c12b60b09064587a2c15961fcb2fb8586261292418992dd8784410dd5e8985599f22492121fb305be82f4c16061f9b042d82a2c3d161fdb051d8e942c5130d870b23891faf91308010fe482acc3d0209810538879c44f566f0904da9a2261606488985be87ecae1130afb04fd85aec3f760abb0f43882aade130ab30fd99dc2616fa0bd3045991c263dba7b0993db820eab6131f03049d834ec16760c8b054587a2c2db61e9b04ad87e4c170655098fe18208c13b94509840087c0c13ea0bf5056e52426156609b51cf982f2c82130c8b041d822ccdc130bd30fd9538261566179b0645824ec11761fb305be82f4c142617d50b0554826d81217b10fd8830c43fa22052b604c35ec2ef616bb05dd82aec2cce16871327560263e7a0b0eb404c7cf4152d4809b7f89c0262db60ddb17fd8322c13161fbd27b85bfc615661f9336b885f8ccfe31fb3049d9efc616760c8b0f4585f6c1076095b172858fc62db60ddb06458262c18b64df1858182df4467555f1bb7882c0c2f36085b062d8322c3d16098b0b2d8286c1bb622d10fc957bc6c1e21730b778c208c3f860adcbb78c7c0c16fa5b411e0385b343f26082336b852bc63e066d21064585b6c10761f93045987f0cdae14cf18fed828eca9e30ddb1f28593c611ba08b2a278c5b64134978f18fa49320415960b7d1c5d5c3c62cba090d057b583c63f921f690f56821f2bee33b3b04d45bdc611820b80a7b8c316c5e35777185ec836e41685677184869cd028ee31e8b27085edc612c230baadb8c7c0c156608530fc99b5c42fc608230fd99840470fd6d718f8182acc17067c810b2d8202c5ef5797184418344463ce0afb0b7d827ec2d7609bb0fdd8599c10ce1e870493879741bf209f905168270c19460b42a538c31e4a72172718526820c44781627186008220c2cb21e5904ac82adc2d9e0dcf0417824bc2e5e084106218590c173267b10bd1885cc2f9e095b0f9e87a2ca6a21fcb1cf959ec63e060ab32ed88e7cc4bf61fcb061587a2c1716095b0f9d893cabb634b5105b6966c43fba1f3d0be7960844a0d79b18fde8c21ab36308290b59998c42f9e1fc534588214c3f264cd10fb182f8c12a24b310b1882d142d623ca90f238351c2d7609bb063d87e1c17f61727040b87a9c110a1e690596858742daa16fd0bb95a2c610021f030b6d8276c19161e8b04458596c19560a1b279082de417061f390f1182e04141a3740a598c20a410a61f930fb182f8c2c620b451e548791c128e0d470b5d826ec17760c7b057d87e1c17f61727061387a9c110a1e690596859d417920989177d598c62e9a42d106c887f243f8a1e110b4e82544dba27031042985b6c3db60c8b054582f2c3c36171b069685eb43f7a5ad104d45c0c63e0659d1049d82cec2e760c8b0f458262c3e5609eb058d85b6c12b60d1b0fc982e0c1a5a0c230bf196b4461fe36bb115d5b74610521f87042385aec13760dfb05bd9ae42b3a30ab30b5987d8c110a1fb30b3a85b541be617730ff38285c2d760c7b06bd82bec100e22c0ad68c20a41bd21e6906fd85aec1af622dca168c7c4c3f8a1e110b4e9994299a308290b598214c3f261f6305f18802c3f0e0a4704e285aec3f760dfb0b2387f9c1c0e0d450bda878d4126a1e690bb982fc42cfa09e8a5a8c28bc6ce67390a9a8c7c4c154617a304d1885cc2f9e165b04ad8322c3d1608eb058d85e6c3f96091b05cc87f143c22739105b685a741a5a7f91060698944cca31fb105bd826ec108e16e70f828802c2daa09e2b128c7f2410520d9104a882eb41b5a1f630fde9f20413520de90fea879a4176a0dfb04aa85aec3f0e0884bfc8c20a43c5a362105138789c12a216bb05dd837ec2ef66b918f3492e46146217b0b9c8cb45c145d53918f969048417465d90bec8c5fb416315d91861e94782db2309230b9187d12eb2317c905e482fc468114591869a85dcaf3230ad52cc8c2fc4d5216991855987ecc19c6093b064585d6a832308530b6d8376c1916098b0b758f01c17aa0bb5388882d5441d56a91853e827a295233d790b525ca4659da1f1aa948c5b8c16856291844187c4c105a1e2d059187d0c14c574918b5987f9c122e32e6a248ce22459ed78918f089624611061f130fe282e6416a21e9d1b6e835ec16f6177b0b5d826ec17760abb06fd8211c3df61e2706738d5ac105a1e2d0b3a82c8c95420a62b688c21349a230c9d04165d446110616b304b18358c16c617630fc18290c797571118fe48376c4b8e098b0b758316cd4220bb4a708c7f2415d60b9b042d82ed4b2020d02ad08c5aec762d6a1184748340a94230c01041482aec1bf609070f20990043cd16c11848f820242f917411857d87bec2d760bbb06fd85dec3d620ad114135c0463e061f2b0b6d82de418461f92aff0c2d0c2dc61e84a7f0c2b543cd177e1844185c643f8a0b510f0887a746dba0d7b05bd85dec2d7609bb05dd82aec1bf61667042387bec3c4e1e2d04169d00416461675255082d0aa3c3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d4105da53fe651d6088b0645820ec166547f984be82c62f7f30d6f321c8313c3d2a6f69061e911e4daf24ef9047a8b3dc1bf617fb1ad385aec17761fef0643836ec12ce0df904fc83564edf2089f06aa9bbe6122a3378a77cd9be4166576f98600891b4110566f9840087f241052083b061d828ec2c760c8b054587a2c1316088b05e5837ac10b609db0b0d85c0c16061f9304be82f8c2efa09a904b487ef41afe78b925bc87cf410fe08cd1d5b85a342f1a0cff041294ae296f30825254c9a2e410fe0cff3ebcc23b411995d798b4e8e6aadaf30b99243c82ccc3f92083b061d828ec2c760c8b054587a2c13160bcb04b58336c17560deb0fad8216c13b6161b1d5085c0c16061f930429825a43f7a1f690474825f41afe0ce30412904e410fe1f3d254c511e690f24078bc3cc814cb0f33791054e9998290f30b33383cc28ec3d16085b1875501e610021fc9041482ccc10760c3b051d858ec19160a8b0f458262c11160bcb04b58336c17560deb0fad8216c13b6161b1d5085c0c16061f930429825a43f7a1f690474825f417c60ce306bf924e4b672087f041282e64f17208cd0b46823b412420cff295cc2e046f220a9d04a0835ec2d760dfb0553928443cd20d190f0e5e2e610021f410f065a2e610523791054e835ec2ef63ec10b5d82eec1bf60aa70f7d879a417923e6b0b0c87872b6730c0104148b0c43e7a166704b382d9c2d760bbb063d82bec2ff6087b167b914e63cd20bc90be485a2459054939841282e6482724259043f504e6100208290b6687b3477fe1e0d067f8784c128209c11bc887d741c0a0d7b06c282e142d760d6506fd928445d9a085eba1cd2c0418015439bdb882002c873171537ec510e611065a59381c8fecceee209f8b81cc321c2d0e16bb05dd837ec2ef62706b7ecdab648fb14fd98b989bba4b5d157d9849087e32cfb321cd040051f6610021fc9049e85ccc58fe083b051d878ec19161e8b05c58222c179616ab0bd58336c15d609db06e58ea843f260853060c823f42fd208190f0982ed43e92174905a082e043c421f85060282fe2d5b308252cac821fc147a0911346c85dd46d166cd986fd85fec2d760bbb0643836ec12ce2c3113275a3663f920cb3163f820ec18760a3b06be8322c15161e8b067f8336c3cd60aeb042d8276c2d3a17030fc985da411d21fbd0f0983294176a0d7f04ea8227c98b2085f0f8a94822b2b31e3d20ac832ca92b308010fa487b343e422d6ea0acc200410760a3b0f1d8322c3d160b8b04458216c1b962e7ead2cc599c12ce4a598b5d82eec1af617fb1383509663d3a4c58be2cc31f41ab95c598ba187a12d8b30bf30459531661802082504888b0c42cce096705b385aec17760c7b06bd85fec10f6368b2fccc7ec474425598a7ccc35ec5c1616bb059385cb28f330c010fe287ec42f6216510be887902a7331e9d04168289c3c4e16bb05dd837ec2ef63886aaccc79443c81659985a88db7412ea1f04acccde26410516999840087c0c3f320a590680822042c9e0a9505a7833c416aa1f250f3582a2c3f1616cb0fcd9f06295334219048687a7463d61e511b105f266180208831fd9827e4e93309d90f6c8a1b2c9330ba304bc512663ca22fbebc4cc289c3c4e16bb05dd837ec2ef61e691b4592e42fe3342190f4e8289c3c4e16bb05dd837ec2ef6368b0fd88794463d54b199b4599d02e6330c8b380854c6614e608830f218250c146e080f3c34534661802082904b885dc4e1e145198fe482accbc320b030b8192bc4141608e91d088b5cc17695e19855985e6c10b60c5b064587a2c1316165b051d8376c742208b305f987e4ac433169d22b4508663d3a225abe0cc5b8476755c19864587a2c10b66d20ba0cc7a74121a0b510f168d8845ad60a26b40cc3004110608251fd99806613f20db904dc88eeabfd3093b059d8322c3d16166b06358ffea8fd30bc504a25efa615661fb3049d82cec19161e8b04ad885cce0227c80aef4c2b8c6a4d6de98414837ec120e0b190f34597a610520dfb0b63879a4146a0de4a4f4c2acc78d60b02a8f4c23a474d6233aa0f4cd93c11917ee9859b83454a1016ee9840087d2411920d2137b859ba62efa2ae6a374c7844f5d325bb058756ba6113a0b30b574c7f241006333ab974cb7fc10f952e986d182f3ac5d308c92e7487d22f9d3087d0481573a610023e8b058482e0411e23ca0b274c2acc465e095b213487a2c16764888b874c5844191d50e9849f82efc65c22e73119757da63f7a1702b7b4cc2dc189d4f698b2785844121d57699d1783002ced3098b055551da62c626740bdb4c23542db20da4b5b4c7d24767617e904d454da616a21e84b1b4c30cc11127d69845987d243c760b8b06e55d5a6147a08893c78595a65a5e0c00a2b4c21342c5979698b18836c2b2d30c01041482f242f9217f106f888daa82d30c0104148220c2fea1ff5066b85ddc107e0a3f0fd7828b4104a1e9d1b108289c1aa22282a134c596c12b60c8b0f4585e6c3f963406aa34c2b743dba1f210fc65e1a6ea22097eac34c20043f921f032f4482a8c174616a306d19e924f9521f19044c83264153216b52754826a4179617cb0fe58322c15161e8b0525836ac19961e9b04ad986a4170609f505fa83204610e16dd2284830cc151161a9840087c0c3f320c5906808a9e29d5308010fe482acc3d0209810538879c474221e5b054587a6cf5926e090f6e5f2a610020ab334e49972489521e8104c09672289530ab33ee4954a4d11168a98b7a8235c16ee0dcf0f2f834fc157e1fdf0bd7858fc187e1e950f9e82434cee20a270b1385aec13760dfb05d38219c59ee0b9d0b2e934a63fe20bf1162d554a61566179b0fcd8216c19160a8b0f458792c1796169b045d87f6c14766629244482accdc124508b314c20043e060ab32ae485e643f320c5904cb832dc159e09cf0f1782cbc115e08810b278a4dc9c121fb305be82f4c1b8a6c092be487f542c1608930482832d41aaa77c9866987ccaaf931fc904d485d548692090504e88238c1732) (ReplayFast.packedGroup 6 0x5a2535a0823aad46b1efb2652528d62f426c3536ca836bcb44a0c990f088323ad86b691506479c3a4b0695435864587a2c2cb60a1b1e38560d611061f1332b482aec2d761f670b3185e0c3cc55fd5844187c4cf0aa0daf0b629b7542f425a25064c8323c3c226569312a82aec2f0616bb0fb38598adbab088325aa85d34ddaa28972d12823ac1916088b14758323c17324ad50f9e8348c732638b2b76ac220c2e320c99054c8323c95aa0d233c6a87f744f654ad593c785aec15f664d5265282fec2ff609bb05dd87b1c2e8e2b8eb26ac7aec409e17babc6ac7c0c13a608b3041d828ec19161e8b0b2d8276c17061f9305f18eb743fc60d7b046f85aec2c6216470fa252d5618020829044187c4c1abe691506479d1542e3262550bc18330c118616630fb38239c15ce16bb04dd87eec15760dfb05a385b1c2cf609fb0b1288e7415ca1e8906c482b243cd21e41052882082c4ab08830f898798c4d3a1f670691891bae8ab28972d12823ac65fe4f20bc2ac31e4ff2a4c952f8a9d6542e322cf723528323aff2b17a136ca8357c2c7a70e92bcac3264aed21ebb0bdd826ec3f761ec70fa3858942dca0ae504e982424fad16d9596188b854671d7595a64a97c54fd2a2c310b3382d9c2d760c7b057d821ec994a4aa506475fa561abe3dcd0b1e82a64512e08eb067582bac2dd65a95864582a2c3d16098b0b2d933c2c52b0d1d0b8e87c742ebe4c5906af53256158a1ec50fb7830d415725f151b458f734912b0863161887e8c2cce34750b5d8fec2be2b08830f89837ec17f617fb0b5d826ec17760c870fb387b1c2e8e09670b7c8589458620cc30b728348c18c57515ba52963941abe1f1d055c92452b22b0c8f348ac32648d49491584fc8321c150e1e870b5d826ec3f760abb0b6387f9c140e0cc704fd8da2c7b9a0a990f629d79410520da323528323ce8725be52c0a833543cd21e89057287a943d915815a40a820243d9148158600820a415921e8906c4879a43c820dd90fd285e7413d20d910ba887d4447b95be5841485acc2f6a1635051a85dcc3cd20df10f6487d9415a60ba4baf2c287ce5ca0c8f3a1c87f74122a0da3144b823ac19d616eb0f758322c1516098b05c58222c1b360b4b06ed8296ca87208532f7885c0ae5cb1e3d0fb087854512e08eb057585bac19161e8b04c58222c3d960b4b27ec56396e54a0c8f064c8da2ca54a2517064382a1c2d0e16bb04dd82eec157609070b2382d1c2d8e16670ff3859ec108e0cc70bb385b9c2ef60bc7235282b143d6a1f6f061a82ae45cce093d33d2823542db20af531328220c2d661f1305a198194180208830b2882544ff4a1e4132f487f443e462044b132c3004105216b30b8685b4c17861fa50fb983824141217730f20879a412161fd10fc482c62c0cb1e850fb98278aff4b0c0104148594412a21e410fc4879a2cf4b08010600858944f1e0ae504e982424ab4a08b3041d878ec19160b8b04458372cc34955a58400830047422165b05ad8322c17160acb06c5986963e9217490fb882d0417020c210f2095a963db216511e3951a96954a7aa58b8a8e8445ae62896a552c5c547d5972a5967b90292a54b0b1d0b8e8237c2ebe70393652d829413f14ca58f9e9d0e2e94b0c010441837ec2ff616bb05dd8321c1b760967300c837e2c14b1e391a7d502969e4a0abb0b5d8321c4a2d4f258f9e9d0e413f61fbb0f438945af64b088306fc827e441560bd906dc8f852c64b67d92a1c8e2dc191d5d25860085b642df209b90f2085fc4e98208e50f64564962cb62bd1064585e34103616ccb092c5c54116541258b8a832cafc4b6ef10f8157896c7e21f9314d582c0c15660b7d33f8518964f564af0bd12dada43f915a25861e94312d44b204b055952896180208830bfa87fd4b84a0aeebe12c282474e55c25a412828fad84b0a9d2fe28de447d82177b380082eec183e1efb3a1c520963f8a1e1129cc5409618261f92b012c30e41041402586008c60410515fc586fd99f142d76165106bd87ec2cf8b0c0106fd85fec2d760bbb06bd836ec2f6263c5841887902878b17c305a15f71616e65318aee2c5de416f21f5912615d71610520d7b05bd85aec13760dfb04238c1143cd171c5849e8363aa38b0c8d04105871612924a7131385fb162c620bb0af62c7f1412a21f04a762c7cac195656c5864587a2c2cb6093b04ed8f3cad58b08830b598599c3fce0b43051985dcaf98b1f87042385aec13760dfb05bd92c62c98b1f03067182e0c6df2175ab462c2434f12148c58fe4947a4156550c5840087c0cae8a1f99042c8333c2c5e594506bc55d16b68a4b45058a9cd12f68b0cd13cc856d1665c20b15103552d16162a6e44b9a2c7c0c512e08eb057585bac19161e8b04c58596c6a5555458ff187e4aca8b30870581515162df609bb0433565163e560cab064587a2c1276085b04ed9f91693d21f92af22d8fc43f256e458559881ac2e060b033d909efa4f48b0c8b04058bc42d48b1f03055987a0c13060c5305298594c12a60db305d9824dc181e160f065782f7c2d7e0bff0fff8320c3d667bf9063c9ae14af0a0b150b99830f4fa0957858fe4830a4187a0b153a4285ccad70b17a1061e98e14162a6204b1c2c2c54bb0a4ff9062757616a20a45050fe485ccc10760c3b051d8322c15161e8b044582f2c3cd6085b2790826a42e06087f0bde823a43f7a0b9906bf8cffc121a1e9d0be485bec13f609bb0fdd8219c124e0ae7314883572e90b08010fe4820ec18760a3b0b1d8322c15161e8b04c58222c19b60b6b05758216c13b60aab058187e4c2ef20b79060c823f46dfd4b0586558286ca60b177905bc9a28410017d058fe4820ec14760c8b0f4582f2cd00a09a8a282c5ccc10760c8b044593c843e7a087ea882c20042d2a0c951dbf85ccc113e085f059a820ec66f20c8b053c85d041116096b05c0858843cc96205b83c85cca840b08010f65832acd80b08c90fa485de416f216c11fdf510163f920acb0bcd8a2aad00b1fc905758216c13b617030fc98214c11d2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3f055f85ebc84b26d951618830fc2cce096710b385aec177643ad0b1f5687610021f030bcd8216c19161e8b0f2587c6c3d961f493c369b6b42dea09f506fa8235c16ee1e5f069f87cfc157e17af36ca87bb458624bad0b1f53fb66d1617b0bbf6c20043e066ced0b7a87bd413ea0df5046b82ddc3cbe0d3f0f9f82afcf9da17af041282444d0da163f3f5685e6c3f36085b064582a2c3d160bcb0b8d87b2c11921f492b769d5a43d3d56ed8fe482254161209a90bb4833c41ad21e1f06d6910e4187d42ed869e98862f9db16c505d187e4ad9db7ead2676c20042f361f9b042d8322c15161e8b05e58786c3e360deb0b8d87f6c3d9608c90fa49b6b4132e0cb705678273c3c5e0b2f045783404c0da082504889f9b4185e0d2d26b65b5b6d81232dca6b6c7f24ead20b090fa7826a4112a0cf10bb4835a42c1a0b4f06d695f343f9d7e6d8fe49d5a416120d7d0fa7826a4112a74a506788da2c169e7b250b4382eec2ef6546d049687f3c13da1e9d056885ec2a8db377b066982f4c5b1d786d840083484b799686d86be89f6ce5220aeca836c2b2c7675606d840087c0c3f3208590b2785b143cf177ad8f95832ac15560c8b0f458262c1796534ca5d6c599c12ce16bb05dd90eb61af617fb1b458cb72db5b78f1058487c24fd5a08010fe485e6c10b60c8b0f458222c17961ecb1e2582e02fd5b4df1064582b2c76766544bb56c2f3cc55a78f0b356c2e0c1ba61fb2bd56c2d9cb4b20c7b043d95da2e55b5b2d2256909a2c55b1f033656909a4b95b3bb13d965b2b616fa08dd1da39ecb2a95b083b12cf90d32895b16c52d96881ac2cb6095b064587a2c15961fcb3d125fcb61b3216bb05dd9c9c4ee5b0abb0bbd8790414a21fb0bd96ce84411655b2d8b62885ccb4494b2d8400918b417961fcb064587a2c159609eb040d85e6c880a168b046487d249b9a170305819b8b4c9d21ecd0b6687b043e420b80b716c20041a027c2d06668fbec3c19462d840096d349b9a63cd0680980b4845a7d0cb116d84042f35422dae169f0b63eba78f0ae16c2acc199a642d3d12964342f35642d8b6587b2c15161e8b06f58216c2e061fbd0f06580b616064c810bcd8322c127608bb06d199f32af9b0825221c59f362d9a1f930f9a92f32b79b1fc905f482742979b0ab3066e8582c3f6563cda2e6993a416061ecd376685b329b9b08010f8187bd413ea0ccca2e6d93a43d9a16cd0fc98364c158a6ecd0b819e8942d5a63610b655bb361002179b0fcd8216c19160a8b0f458222c1bd61ecb046492564c59b1ec10f0650b36156616cd3a668202c11da6f4cba66d320419ba08b2b266c7c0cc9d216cd38668208c11da474cb866c7c0c156616cd041191d3410166f4d8f098336c19160acb0bcd9e8928e9b1f03213482e0ab69b0a1b0b0d87a2c1316534d842d8272cf719434d851d878ec3d160b8b042d8372cf719554d84869ca32ca9b0c0136048d69c4e6e0c87054385a1c2d7609bb05dd82aec2cf60a0706d39c9343c821fd10b5c87ac471ce362505828f2a2e49b1ed93da0549363f921fbd06b485eb2f89b0de904d4571362ff635a705dd8259c5861544da79094132c89b70893d929d294190e26112cb452136184a0c64b826c2f14fd89504d8f8e85e8cb449404d8b6d8276c1bb60c8b0f458262c17961ecb062d9ee36f44a0b02adc6d9f64f4496b8d8bd193c849609738d8441824343e7a08090be482bec2df609fb0b5d826ec3f760abb0b338331c124e0ae71b33820b4c5220b23134e8330c3f496e8d85a087bc29d1b0b990b4a9c0042f61668da12c82a54f51b09f93b7c837e2d51b0abb252c836eae51b0c0104148220c2eea1fb5044a8de441af60b7b0bbd85aec13760bbb055d823ec1bf609070b3d8229c3c4e0c2d0526831343c821e4905a1879442fb208210fce830243cda1e690b189f642c61b2dd71bc850c3619e2322ebe86ca1cc3f915d0d84008336459fe4ec0ba86c7c0c127e3dfb1970514363fe60adcbc86c7ecc1565590d8645824ec9111490d8f8182acc1706095b0f4582cec8a321fb2b706c7a2c10b64df0bb06c368c3fbd560d8b2782444a5d1460d843f824441add5a0d8f1e993a2d41b0c01041485acc3e260dfd15d39d2944a2e368b064382a1c2d0e16bb04dd82eec15760b470b6389e3c108e0bc70b8b8589415ca7fa50f588328418621e410f3487b6415aa1e85057a8782c3ee61f0ab1fac93fc100143f58fe487ef4ebe95df58fe487c942ed275f5be40833f4135165f58fe482acc3d520b950bca87e5410aa1e5706ab831dc199e0a5f04ef878a4143e09153b5a94bd41b460ba306af836bc12227514a97adc6d4cb6a0c793a9a8323c876a0b99227a8357c3c224d74a27ac7c0c2c7a4b75279092c143d1609db0fc996dd41916165b05c187f0c104608b30b66858ec1316161aadbac7cac10365304a5bac7c0c11160d8b064582e2c2db6083b05ad8a2b29aeb5575061e995d2aaeb1e391981595d63e060c352f3a82aecc9aa16bb04e9835ec1166083b1cee828eabceb08010600820a43e065bb50b5d837ec168e16c713c78589413a60ae5045987a241b12083b051d858ec3cd21e41064587a2c13160a5104a08222c2cb609db055582e04170608530fc989efc3ec60be31d6e83564eb8a6288addac300415f653b531da87902a76b0d891fc558ed63e7a30bca1dac2c743e3a08df06af8784417321f3d2ebc596d61b5e751524da87c7412220d5ea4dada454e1d171b58b62836bc186a0ab93a8a85e84e1d2093d2bca5dad611060aa3399a958d43c721723395a85b14f96972b5a51a9a454191e5cb53e5ac2ae41b5d5cb58600820a411061f13063c89a74198608c305cc8cc0c2cc61f6704738339c2d7609bb05dd82aec1bf6167b0bbd85ee43c8231ad2260830c469c20820b99ac7c74c52a0d5f06d785b14ea6a0c8f0f08944d2ea6b0c99049e8a25c11d60aeb2c9ac322c3d16088b389aca3ac8409513585cc8dc441af6177b0b5d82eec15760dfb351a558d6186a5fd4b31ac2a64512e) (ReplayFast.packedGroup 6 0x4a25041f5348e180208833011859643cb209590557820bc1a9e482320a1820a417321fc505a89d08c2df20c87054385a1c3d0e16bb04dd82eec3f760dfb042385dec13f62aa70f8282f242c324fe0ba11c793cde864a710be785854f10208090ba75208e2f425a250b088793ac047614327e185e84b44a798320c453f0ec9861e95041282e6477727dc30f7785dbc101217c92f6187becc61a09eebee1d170c1a3e16d90b7c91894142a0ab906cf5170e16a26ec3040491894142a0c1f2f6182c7c153a4f43361257b0efa7a3a26b761c3004105217c9057d85bec3df616bb04dd82eec15760dfb0b3d8281c2ef67b450f58879a42fa21e410f6c94712c987458320a185abc18de7743286190e0c756d50c385cc87f1416a24b833a089b042de87739d2a2653d0e14626f00bba1c3004105216af0637829bc153a0b990fe28ce04bf8a3ec105bd85dec13760bbb050387becf68a4538b2a1c5a243c814543855990e0cfa7a0b03042987e4c10166990b0a1c24548c4941438bf291892fc870d4b05a585d2c1916098b05c5824ec18b60bdb3f225690e3c96094b064582a2c2f3616db069d9f912f8870801069885cc414420bd0ba21c7f94144954438b6d8376c1916098b27b85610e2f425a253d745210e10161f92b821c7c0c3f262f3b3512954243c255f838f81893cc15654f838600820a43f623ec106bd879042d7609f11c2752e0eae0668c50b5754e0e124e309b2cc150e0e2f360c5b06458262c12760ddb179d5560e2ef635c104165160e162a4624bcc1c20f4abe15983a69485f22d3070c0104148220c8dfa723d2f019720c2fea1ff5051f828b43d3a0a270f1385aec17760dfb0bbd8da2c3f6217b106a889042f9076c8110b95720efe321ed706bf830fc3f9e0c6f0baf833dc2cfe16c5398193c0c1a3a0b1d3a81970f41b3259992fde53c0ece060ba32b81c2c549a0567038b8c8326473e60d8f2ebc8951c14fd73038bf285dd4ea066d031cf98c59c43e56d0398b39340e187a4624ba81c30041a3a0b1d2e1e9e40ebf7a727105138789cb33216bb05dd9dcb28207168b04ad9f0f2bc070c01041485acc10e2097106b885dc43e2e0cb70b3b82ddc17ee160f0f5b82bdc2d8a090d210c8289c2c4e09270b5d826ec3f761fe70433827ec9a321e5d063e8234c2ee60df339fe85f942eea09c90b9b9aff4f7fb0ba3049e832cad7fb0ab325fecbaec107573fd84008c79c19320d1505d1824f41966083b0b1d878ec1916098b05c58222c15560dcb14759b012a3fb0c79041291bf485fa0c010441859643cb2082f361e87be28dfb0c01041482a442d2209d70f4e908645b820db0a17ec30041052723d3e3e8290410e209710bb887c5c196e167705bb82fdc2c1e0af7048690864144e16270f138249c1a4e16bb04dd82eec3f760c7b0b338219c1bce177b04fd8261c9a321e5d0bde831f4d4fa1ef7058e9f9f42eea1e951b6e85cdc1b6e0c99049e82b14e1797e7d8441837e463ce09c3064c824f43da670bd0b6c82b141b6d6a7db93e85dd465b9727d8441837e413f209c312845f1f618027e3d0f6b835fc187e1fcf051f85d7c19ee167f25de829fc2d3a5fbd05138789cfe5a5998afdec300411061e2d0b1687c342e1a0c4d052688452b77b1e9505cc975e2977b0b1d2a5e82b141b6a1eb50f77942f415666ebd2e2689cdc6d16201138e28eddc2f36085b064587a2c2cb6093b051d9b824f6596ebd8f4a82254e38a0d9f295e82c0c3efa3ba706459ae743fc67c80a95ec7c0c2f36085b064587a2c2cb60a3b158a9ecb2a97b25471cf997cf42fca1e9538e29b4f48c4970bd9bdd9e302a17b3a110b2d8322c2f363b76af9ed3cf4187a6d3ca79ec30f4e67a0c870b5d837ec6d163bb906c792cf62e2a4624b99ec945c1b3e0a15231250cf63f267d3d86ed8d1cc6c4d6d3d9d0885a8c84d21f7d3e40594f618020a27049385aec3f760abb04fd82f242f921ea116415f8f63d3a7f19210c8289c3c4e16bb05dd837ec2ef6368b0bd8830c482d1723d84418350c3c1e7f1905bf5f0f642e65fdcae1edfc6414fd6c3d9ceb90862987b093d3a1ec5a8ca87b0b0305be9f202887b16b306b99f712b07b08290b59831542caa08ef22788587a807b67d91e385ff7610622514afeeca3acb4496fdda3ee821f416060d9b054587e6a8fbb60c110755ef76fb8a16b2adeec28841ba16bdd85a185dcc12267490a9eec5c543e6563ddbeee82aca87bb0c8b1a2a5f77617960c2b064582e2c2db61f3b28ee597761566179b062d8322c1316093b06ed94776aaba1fb2b0eec300415761e7b1bdf57b7610021f0306c087e6410b20a5904cb822bc1a020881302e91d7485ba0825326e50b762fca0895054a87d3c169e3bcf05aa888bac9bb0ab30fd985c541566093106d182f3c2dc24ced048882fcc18160c130532830bcd0ba1f4eb3aec5f541089475d8559837143f66435d26ae8253c158a30c127ce50d762fca0895045985f4c3e9d4d5da12e85c548ab9555d86628284c3f25455d8559822cc2fa609d305f987d3cb53a0d93061a82ae42f421f6335068d69c4e6e08d50b6c8321c3d0a16bb04a882aecff4a65e8b12ed4da484bb1f87042385aec13760abb0b3382a1caed27c98a22ed6a743f261ec50b705a1762d3a16313a529b0249fd9605d855982a8c3f66171537cec2f4c11654f9db09282acc17e61f9306c982b1419c55b9d9a3a85be2d73b175b0b6d8bec2e73b0ab3044585a2c19161e8b0bcd82cecd1114d9d8b819e6c41605559d841482acc2d660bcb04b5824ec3f660df30bb985b5415ea1e35061a879a43e9e09691de755a7610021f030f7a827d411995a9d8b8a94a72d53b0c8b26f852a761612177d06ee54a76809a4b2d2a569deb4993a1fdf3b5653276c93a179906e79b6b2c93b77ed055187e4c118a0cc50b6287b14aa3a0997065b82b3c139e1e2f0597822bcc0da425936ca8b0c43f9e166704b385aec177608b306bd85fec6d1632dd061782f4c6ef5551dad0e9b6b42dea08d705bb8797c1a7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x750b864585e2c2dc24404a285c2e8c2e2a17af26059842ce21766e91bdb9c02ac217420b06be82df42c7e233b1b5d8322c187e178b049885b84104a6a8d2d2c9d5a4e07268190f4f5082e1606179b064585a6ccd914c0b8b8185e6c1916169b049d82acc91120ab3370482b72e017177d32795402e2d1e2e372ff9820946c6d5ff3b4f985c643e320899054c836d473e634010be58322c15160a4b058d8226c3e7a5d793079858fc187e3bbf04718224c10a20aed05fe836b2d3e70ba30bd782e6416ba1f3d267991bcc2f7a74f33e54824ec1916179b317951bce2e06179b064587c6c12765d792279858fac5e70b031dbb82df42efa36bb3454533ce158a74f39b9b833baa9e7174d3b06593ce161216dca279c2acc7aee1fb3044987df415d970f3854c8c41aa1e70bd50fd9583ce3d3a39aaa079c2d643e497f73afcc83002bee70ab30b1e9f4f43f260c130fd9824ec191609eb040d85e6c3c1a7d79058158dce180242190f4e9b8cabae70a9d116e5b5cec7e25b70a6b9c20a42e9a597338b987ea49f661f8eacb9c20a42f524fb305475c5ce84e60a4f04279178c1b1e1e9d253995c0c161d76738600820a41b520a31057e9b7a4893209b0a539d3164a3f97273adee82002a4e71fc534f1589ce1aa22886a139d178ce0e57c7386a8971ce17e20a7d3c4085f243cea3346b239d3eccb0e645e30417561ce3e5a7072b439c2f1465b9487384798378ae0e70c3d3cb198fc4535658690fc99efc49be14fb38600820a4e3660c41054885a44146e0d370b6b82e64b3661e9d04d8835ec2ef616bb05dd8599c3c4e4219161895c0c2f2d59b3a2f18275ad3670a1d046188aa2e3670c010414962cc1482097106b885dc4101e1e0f047b82e6413920afb0b7d827ec2d7609bb0fdd8599c10ce092705739d2cc99671e9d2a595d2ce8bc60af6aa59c243484321e5d161898a42b16708290b599d8cc137a0dbd0bdf82e648bc61e7f219982434c64608090f8f830f4c2857b338b3685d0c1bc56b338fe28db7416a20b7b13d3879b2866717e50f4a85a54192a1e6f0f8f87e7c83221f63250982434bcc20beea499ca1d4154d713386008bfc4586217b105b3820c4ae816e339d908b0846835763385ae960cc107e0b5f05cc9344ce4656a3386c487a2480497233861e92024bd86458304df918941b7e086f050a8d7ec153a082537808267ab0670c01044190f4c2fea1ff504af9144c1732082d05138789c124e16bb05dd87eec1bf6177b04fd9344c179217c905e28b30287a70b992e899ca4c3e5a443d268991d4ccea659d332898337ab3a70c0104148220c121a5383210c820b4b6720b23134e8a6ac198617433ba99434c15f616fb0f7d85aec13760bbb055d837ec120e0b27045385dec3c821e691d1085cb42d4209a1043a859b44a4e0b18a869c300417923e6b04d087aec169a09bb04135dd4e3ca21ff11c2059d4eca260afea3a9c5acc82a609732aa95ad4e1802090d29c1820b4149a3e6b0f2085bec3fe209bb043387972aaa70c3d22c198fc453560b6f0fc982c0c104a0be304be9a2e282a74e53061e9160cc9260baea729d7a4c970621f3044182434a7066771041683134149a269d304987d0c19ea08750f3a9514c3ca26e92aa29c30043f9208290b5987904804a0abb0f5d836ec2f760de9051885aec13760bbb0fdd826a41af60afb0fd38585c2fce0d17060b85e9c2eaa09b105e485f24bbd20b9d06c8824643d121f710bb9829743c6617bd0b85833a417c6162b118c87e4abd2742593cf15ba4e110653830ff899dc4105a17c92d9c8313450820cc3134e5ca4e8bc6443d05bf9724c99267512ae49c7a54ae060c6ea649c30f48b060c6f3249c20945fe232dcbc49c300415760aa71c255224e3fe21f0d314887972c1270c0104418f0e47d821e410ff887c342f92082d057d85bec189a16bb04dd82d0c174e08670fa182e743cb95d138f4e85a74ea254d138bf29340aea2745e3053f9944e87063b76a289c7a742d3a0a3f179b878fa92271e5127cc87ec2a2270a270f1385aec17760abb06fd85decd3c576138f4e82c343ca255830fd85e84e10020b81133c82b8294271f033df185ce4f9020b83380982f548ee2095aa609c200412821ff10f28832341702082106ac89efa902757e32c215c04e3e060ab305c19f204f48a165aaff1c26ec11cd6fe384418330c11860820abf1c5e84b44a4188a3f1c5944c0497be3a76282d6412f16be3860085a74f20573e38b4e97ef2a7c73fb3064385a1c3d0e16bb05dd87eec1bf6177b04fd88b028bc70c3d24045e78e104a5bbcacf1c28f4967969e3841487ec48f32337aa8f1c599c130e0c010441827e4e9320df8a771cf39cf2d176e3a54e826a2adc767d90b6659b8ea38217152e905eb8e105216b30bda82b542daa1e690bb985bf42e157ce3860082aec2c8e1e410b5c87d12a9c70c010414825c41ae20af706db87bdc17321fc523b49c2043d917f638f9e831fabec70c01042e83234ca861ec8abb1c220c11aa16d90404989743d0a1f8704238311c2d7609bb05dd82aec2df60a87056385be4ba4a17231b005e58e1802082927d19168c15221e9104c88275c10ae4143333185e84b44a56638b0885e5accc748630be291894c2860a15052b8595c11aa08090b6c87c14108e0c4704dd82eec2df60a870563837242df208e504d25218e2f2e6f430b6b8243417321fc50f4e95c8adf470b991b8053e8e1802082904b8835c416e20db720a19d68c1b9216fb04dd8331cbb4645830f5b5768ec28617b7046a913c2eb4717a12d12858443d6d45a3ad519928c17de1e7f20a19fa8c2f425a250b08879bafd470b990fe282d44c2865ec30f8f87dfc10120a9d344056a8e9946414329519160c175d52a385cc9850c2c3e08090be48f75cb0794ca38bd0968942c220baeb251c300411064d230bfa82034147e0aef3e9185f142c220b9905a895c8c153a45430f1f55c8e3f620b7b04dd8229c12da1e6d0fb185ef45ff60852b191c5f248a8a165cbe91c7ebcde86) (ReplayFast.packedGroup 6 0x1f95042a8795c1aae0c770b3b85b3c2cbe0adf0f6f8377c1b5e1f6f048897f6cd1365f5b244a9deacb0b55fdb840087a54152a089506478287c153e73db05c082bc4a8b63314b9edc20042e121f490f1083192fbb74b1b242d820ec18760a3b0f1d8322c15161e8b05c58222c12d6093b0695879ac10b60dcb058195b6ce5b616cf26f855b6e2f4246e90f089420412220daf05cb952b2e5b762db06d7937c2c5b71fc905599256cd0b64df10fca821541aae16770b2f82b7c3dbe0ddf0fb79e26cbeb6489515d38cb7440e15f5b8f1c8b272deb708290b5982ef43efe1e7f0b4e82434d6655b5b8b599cd6c1ae6489ab9adc20a42d665c4d344d8da1c4d0e0bbd0fbf87a74121a1e6d0b18919841b61595b85599a56e2fe61fb2a4adc7a54152a0895322d9196c9be17e5b85598202c5f616e5b840087f2418e20a710ba482cda8cb708010fe482acc3f2a1e57063b8287c153e0c8f0b3285c2417020af10f929516e59fe08c8b22dc2acc2fe6790d2c2dc30cc153d685b86ca937c290b77e9b04595c16e2df2505b864382a1c2d7609bb20e58211c15aa5ec4bbcdc35ec16f6177b0b5d826ec17760b47066385a1c1b4a16f9055c87892fb37087b29395766e65ba6c091b408218c3f4608f91a3a5166ecbea619abccdc2e0c1ba6699b85598334c3f6661010bed5866e3e062b15054f5fa6e77621f02af4dcdec41af56e9b8600820a4152216910f48828dc10ae09110f58835ec16f616bb04dd8591c2cce084716188f39c3f6a167504a287de43e09789b8fb782444d1375c4d1b455226e110616b306b185d8c2fde09111b45837ec17f632a70b5d826ec3f0e1e471440823e41a894b1b8fe482acc117a0abd0f5e820dc17ee092f0b6f82cfc2dfe0dff06f7859bc65c209110bcd87e6c10b60c8b054587a2c3e361fdb051d822cc196609d3350d971346d16521ab50dc7c0c112a2b150bcf5486e3e060b8306698b94410660a23049285e7c15da0c35055c85dfcd396278eb40dc596c16b60c8b05c58362cb6e9401b840085d041a820e04b7f5c7c0c1476163b0f458262c13b60aab1c9556fae18f270e90f4a820947b9a63eb8f9e8b84c77726ca4aef5d09645ccd6deb8b6c85be29bd708290f58858c41862228314935e7ae95220cb2acf5c2fc414fa6322a4f5c58c4153a444b39e5587aeded6094928b593bacc6024812a775d178c10021fc90438822dc14ee0d7706fb87fdc141e1f01069487ddc173250eb04db99dac3f8a169d2fe29340c2fca0b151f6085adc5fe25272a875cc3042db60c8b049d97dae187a5868b7b5d678cbcd54f6b8bd082444fdd216b6b3b5c7c0c2dee2fe71c97890242db60b8338b58e85c19161fe306818792c2d5617ab0f8d82ab417f20aed04f68788cceba09d0b8b5c7df4742d516b84148225c175248133239579ae131e0a97059b85cdc1a1e1e8f2409935caf4d70871044b822dc14ee0d7706fb833dc3eee0b373462826dad8d70ad33e2c531aeb0d60ba31d0882e5c2cde16b72925561aec0d65e24b435c2acc3f6617f32835c334c1665606b997085e6c3f36085b2d4a8316a9f5757d904005deae3f920ab30fca8215418ee6daaadd5c23ac3dd60c8b05c58296cda4163ab84da8e7cc3e665dab9b7482f2adb571e293a8a836baeb570b15324c556ae3e7a53830be48926c2c5a0afb0b5d82aec2cce0c01044187c342e1a1e410f2682d0aed57170321fa82c0acd576aab1cf951aae158a16c50b5756aae3fa67c80b555c7f2c18561e8b05c58256c3e7653cabe55c5c7490115cab844185c8c1a460de4ba55c2c345816081d0616512ae18020829262c8b0c414fe166704b382d9c2d760bbb063d835ec2ff6087b0bd887ec410620a31101656cae3e7a53830be497ef46f620afab195c7f24156609d5049c9b72ccc560c8b044585eac10d6096b049d9cb2c184a62cb065587a2c15d60bb50baa826a43f660be9050982912cc571f2b047585b6cbb960978b515c5e6c3f3674cb042d548ae4f0a0828b115c2b54186a0af4be15c7c74107a6f42b615c7c0c1106682b04bc835643d0a0b830b7190f12d0571f030b9c82e0ae0570d8705c385aec17760d7b06dd8f0bc67014fcba3f485d141a260878b3e5c3754676d47cb8bf499e2af7970b81057882322d79709511d4a87ec2e7970a9d136e54f2e2e3a5f8312fd50f2e9b965d4abee5ca45c73e55dcba4e582ed2db9709392f655372e10521f873e6285aec1462384ebce5c2f14839669cb943a8cb7293970a051df982e4aa3970b79393987e128397082906fd8b632bd970bcb0be587f2c19160a8b0f4587cac1ad6168b063583094c59572cb8435825ac909962cb840082de461fe0c65279085884f42574cb864582a2c3d16088b0b55821ac17561e6b06559bd2aa19708290b59837ec3fce45910f345bd2e10020b5904bc89efc2ef20b8105a08350481e60e050512824e42ff1634b8bd087844a09a17ceaea5c2d443e096d4b8b1891fa29a97163123f48591c2d760d7b2eb982ec42f420d9128a55c52e11e209a8a8a5c2d641aaa17790f958d5cc11556e4b841482d448ed20d7b1d4a85aec1b523ca8ad25c2754127228f2a525c28f4f895724b841294f8aa497095b0f4582ceca8957c4b90b983454e55a0b5b10618a3aaa8970ab32444909a288974933050e5e12e2d265a9cac25d9ba463f5684b8fe482b2c3d960c8b0f4582f2c10b65f6904d45be2e51d662e8a7c5c21fc3e3a6a44abc5dd9ccc915678bba45964d48b157b8b844185acc3c86094304b18358c16c61763061b828dc101e0b2f0f6f8290c42967bdca2c5c2e6c10b67ce8acc5c2e8c9d163a10a4c5c7c0c15660a530b298794ca7ba177d058491c229d1708010b2d8796c1ab60c8b05458262c2f160acb0f4d82a6c3e92174906ce82d042dba09210b705d22e1336179b3e745922e3cd20d51053e826c413d20831060487902a117500b064c9142c2fca710b0fe482e8c2f5e08950f4f830cc111209dd0b4d87a6c19160a8b056585e6c2f9617490b8185da41351))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab706978353c2c22705aa94bc3004110616590f2c825641a5e0d4f0417828bc2c626e4aa24bc5acc2e7e08bf0f5f828fc3c7e46172eb982c4cb4220d7aaf8bc7c0c2f36085b064587a2c2cb637d0a38bc7eccc45a1702ad8bc2acc2db60ddb06458262c12760c5b3f435f45e3e064ce705595b45e3e060ab30b2d824ec11764216a28bc20a41ada166d05a8835443ff21e690f1a99004183a1744af0bc7c0c659e2fe7064582e0c2db65544a30bc300411061ff50406828fc15de1e3f04e2927aa842f0b830fd985f8c16fa0b03045a8582aa82f51470fc95905e2d360cdb049d9c10ab02f481705c15a05e19c21ecca40bc7834171a08cca80bcf3cc12760c8b04f58206ca28d6fe785598596c12b60c8b0f458266c2f360b3b28b05af9e3f9265a734f382aa42d524de70459820ecad8a0a3aa6f3c2accf3ce16db32f3c322c12766e08bcf3c7c0cd9ce0ab2b4f3db99c11665567277391894512e08eb06759459c2dd54ee7840087f243e060ab30b8c8226419320a99045a85ad4f1ce0a710f38822a4a9ce6ce78fc99339e17e61fc33e405539e2db60c8b049d9bc22f1cf1fc905598f36c1b2a1f95042a8355c2cee16cf0b2f82b7c3dbe0ddf06479d59c1b5e63670b6d8276c19161e8b04459ae32c6cf1f030fc987f0c17064b7527909a06aeacf08252ed35559e3f920ab3065e82af41c06179b0fcd8316ca2cf0c8b05458262c2cb61fdb2a785b99e3f920ab3041d828ec2c760c8b0f458262c1116165b049d82bac10b609db05558586c3f2675a70b8c8226419320a99045a85ad4a0ce0cbd055e8380aa0cf1fc9055997e0c1b2a1f95042a8355c18ee16770b678597c15be1edf06ef8323cfb4e0daf387487a5469dd7da7a79094c12bb4f0c79387487a547b9975a7944b8cb848c4965a7846283314158a16c50f62836d43e6a0ab50f5a954ec818e50a73f93821c43e2e167705fb823dc3d6e580733e38322c1166088b05e5828ec3c761e8b05c58216c1b961703058196e34774e7cfb16fd85cdc2c2254e2a853c355c106e54070b6b5fc9ef78e7d270beb827dc125e0b3f06f7859bc65c20bbf37a385e6c2c220c8b0bc78222cbc4d7d27ba138795c18ee16cf0b2f8357c1b5e1f6f333d9c3a42f42522706458222c2cb65e273d1382c0abc4f1f9b042d82a2c3d160deb0f658286cd5f57a27b9138272c1316161b201e5c89e11ba1f48a913c7c0c159609eb040d85b3414463a83357d5d09ecf8e086f056b85f3c107e1f770b779c61cde8e093b0f9d85e844b765fc7864582e2c1596179b06159ee32cf8f718730809601af78f0c010441822cc10760c3b051d858ec3c760c8b054587a2c13160b8b044582f2c1b36085b0b0d8372c65c2170305819731cd98e16590f2c825643d2e08b70b67834bc2f9e0d4f1dd38b7ecb71a0a2f04178343c2c620b9937255731e2cbe4df0b663c7f249be21e57063b878a41abe0daf0fb7999ece1d2087d0bd092564adc540c786ca85b7ca80e0b5eb7a3d99ecfa8e5f87056587b2c1b960c8b0f4582e2c1276085b0f1d8cb84e30e08b2bea3c7f24156616a90b1482b5cbc8e08b3041d828ec19161e8b049d8216cd11151478f8182e0c3c1a082304665791ef88e7186b723c30042d660abb0b2387f9c3c8217730fe8824d43e894a47844187c4c60ce0b43114e8318af88f093b059d8322c3d16099b0bcd85b6c2fb6083b04ad85c0c10fa1f03172882e0c1b260a231c3f57e1e10021fc90f819f21c18e20a710b38832a41bee09010f8087ddcdcb617490f4a82e64dd0e7187049d82cec19161e8b0bc58206c12b60ce13e5d85b32e30f0ab32f438322c2f367e87b4ad82c0abd0f165b3efd5ba1e1166083b061d8322c1516096b0f35859943f6e0ab91b1283564c50f16d90f9282edaf90f4c8706ff9501c18fd4c878f819301c177e1fbf0bdf9281c13a64f072f838322c2cb6093b2d039e66c19655f078bed820ec6a294f07841482acc124a6607049d82cec19161e8b0bcd85b6c2fb6083b04ad85c0c160617f33e408b94410660d9304cf9a6446ef60895061a82ae4d41a36bb1afd97c544f1e0de90b5d879a41af638e6b303c2accfbf6695b21345681e14761e8b31fd5281e1166083b061d828ec19160a8b0f45824ecd6f54c07be7d9b7eca80f58070645824eca7f64bfaac03c7c0c1566179b0b6d85f6c10760b03045985fcc3f660b3b0f458256c17062e5105118364c70fe6990a5fdc22ccdc1a0a3aa9fddb824156563fb842d90feeb2b60b02befdc7c0ccd5a0ab2b6fdc22f42dfe32e10bcd87e6c10b60c8b054587a2c11160deb050d828ec11666afb0bc782e641866179f055c8d89413b234750be19d432d5f7080133ec95b8c11924959316687b32f9f708010f4a82a54112a557b06458222c1796093b27bd99f6411921f492fbd85e7c2e3e170925dd57deeb69a64cd2d4e53dee2f1e29bb36bd830ec14760a8b0f459adee3eb6085b04ed85c0c16062dfb05599f96c3f656d7b8559822cc2fa61fb2aabdc2acc2f36083b197082c0c116617f30fd982cec3e761e8b05c585a2c18565b8d14dd959ee10667c80b33dc7f2415661ea90fca821543cae0c77056f87b7c1bbe1e2906af936ec3d2a0a95044a8323c143e0a9f39dd99eec1916092b041d822ccc3361e5b05ad82a2c17160d6b06c597f6acf7708010445825accfb273db3de552eee15e20b80b9ddc2b2c1b960c8b05c58596c3c766dbbb0cd822ca9b771f031ee6825d41732368b0647837ec2ff616bb05dd8321c118e1747369d821943c4a5cbb05658272c1b960c8b04c582e2c1116165b0b0d878ecadc608b33e5dc288c17055cbb84009ecec1916092b0b358206c107608b306598234cf6d20a1f22cd8796c16b65d0d054582e2c3e4a0d6b06c582bc4e7b60b80bd9dc20041116096b31929cf6c11920b810fb882bc489e20a1eb69dc2a7c15726deb32fa554ee3f920ab30ba69f76c2cb61e5b04ad82d6c19160a8b0f4582e2c1596092b0bcd820ec1ad60b3b06c58cb84160608b30bf987ecc1b2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82504889d8bce19e64aeb957c7cf4171d52af864385a1c2d760bbb055d837ec2ef653f6ba57c3004fe9e0882b257c29fcfe5e68af048a8347ad15f70af050a8367ae15f0c013a529ec946d166f2ebf97d54bcd0ba0d9eb797c321c2d0e7e4f0b5d82eec1576177b0fd885ec4178263c4b997c200412760b3b2ff48322c3d1608d9056585a2c46f5552f8559947f43e7a0d8f0444830ccc09e322f2ce79b8bc1916093b2879908badc5f17db041d9df22ec5f1fdd3f8c829fcf3c671c4bd17c7cf4cfed5a2f844183134149a0b4335678becc2ccd422f8435825ac184a1664b617dc0bc1916083b3d968796c1ab60a8b04c5835ac14d6602eb817c21ac12d6602f861282992805f16a30459820ec1916086b06128bc52af9f0ab30b598234c15a61f33396785dca979f080105c08222c1916178b0565898babb9f0acb06e58322c1716165b049d9173e3c7679cf9d0893b3ab39f0cf134e7cc21cb316458b27459d22c3d160c8b051d824ec9d9f7dfb04595db3e15661fb33e40824ec2d461fd33e675ab3e180252cf04415cb3e1be64bfca967c2c341a1a2114a167df1343cd17ccf8645820ecc2496ccf90759162a999f3e8b05849713aa99f0c01044182444919e5b8f3fa787bba919f60cf04f75c33ea412440f1b455833e574e35a71e435fd3ef55a6a8d381c91d3c13f20b0d06868a1b28e9f0c0104419eab4d51a703906fc9753c185a0c4d052688eeaba9f1e272ccc82eec1b32177b31395953e144e0d270b5d831ec1576166704c39ea32a29f095b051d8e84482497e4f8b439e93c1776177b0fd885ec414a20a311b435e93e18020c8704c385aec18f60abb069387904149a0c2cae27c20043f92095b05ad87a2c17161fcb06c59413ab09f08010fe48222c1796504fb8a582e02c09f1f0305658372c19160b8b0b2d878ecb959578fb1b482224742244490fa456e3e574e35a7137d9a26cc71d538f86ea826a2c71f1fb1051889a1afb1f0cf70b7b90964104a09112ac7daa34e0727aad13275e63ef2ee7af73687830f4bd1e668ea8c7ce8442d46095b18809daaabd1f3a110b518596c1916179b2a1e59a3e535621f30b8182c0c3f7a4b3d21479f2ac3e7a0b36a147c20043f9261eb3587831c412021f01310782cdcc81e462537f882854122a09db05ed87edc176e1e8b05c5991341096174b0be287b84136e1f910b985ac3e3f9209a92a21883ac10320853064587ab47e756d0f840087f24a81e0c71067b9883cf41e760f061e92cf4166e4625048a82854c81e0bb70fdb82094c899760f861e96fdc166e460f8b8a9483af41f1fdd0f9e82cdc2e2a46252907c5a8c8291620f8bd08d75c2e2a093d046491894779a0acaaa07d8fdc8ced640f967b9103e1bf617fb0b5d82eec190e0dbb04b38993ac01f42732f355003e144e0d270b5d831ec1576166704c38993acfef677123fbc289c89225382adfbc2094d7ef0b99307952fde154a74430b5254fde6d167f72b1fbc2444abed43f7849e9e7dafbef3a1104ad87a2c16760c3d2a25557dea3fa1fdd22fbd492c742179f78b8a967de742216a31bdd909a4921a47dcb0fbc28f4c7e141f785138349c2d760c7b055d9478aedef09e9050487c3acdef1fc9117582acaf5ef1fc90b8c87c6411320c99054c822d42d6a09b5048896ddc557608010fe4831c42ce20b3704129c3dcaaee0cf6b87bce8442cb60c8b0b3587cf4b77a3bb90b7b89cfc1bf208e306ac98a1c136d5b77840087f24caee0a710f3882cdc104a0c3d3b8487cf4b77a3a170b7b555de3e7a60f2b2bbc7f2443e609a8bcbbc2a8c58626d950b338259c2d760bbb057d85fec9e6e4677064c82cdccd56425906c7519de187a5e24bd3bd64043f915a77aed58e7cad4ef0bf12d9c529de3f920ab306ca82e542f2a1f95042a8355c18ee0ccf0b678297c3dbe09df06ef878a413665076b83bc58f4a96d507785ae9cadc104a51b7068e82c742e3a1f1d314a8237c2ebe0d5f3d5682444e0726a8d33468287c187a09153adb87a54aa9a42fcbadbd4a94ef5609f90b8c82e64153e1e3906479ea9452f951b7bc5b95adc154669153e5b8323cb0ae0b9931f555aded22a7cb706479615c173260a5141696faae56f0a99044e9e2dcc96e7cb7b48a830f4191e0d1106af952de1b464636b25bd34dcb16e0d5ebc5bc7a54b22958b7b39b8b0c42cce0967348a85aec17760c8f057d85fec9e6f2cf70f9e8a79cb6716737861e82094ef560a9f050a830cc176a5337847582bac19167d378f458596c14767b2ca69bc5d34107a4637119787a8c2cb61e5b05ad8322c15160b8b06a58266c2f3616db056d8362c2e063ab72a1c9cba28c6f08010fe49af9c3d6a09b50b9a832d4a7ae0aa90b54838042c5209152feb96dc43db609db2d8b82a2c3d161fdb051d941aaa06f0ab3043e87eccc202099aafebdcf5c3e0616db0f6d8276c19160a8b0f458596c1bd60a1b2c0b5cf5eabae1f92a9ebc20043f9256d70538879c411520ca905149975aabaf6fe7280b5975edae641d714d585c0c1606087d05be8266c19166416a0ebc7b6c1bb60a8b04c58366c18b66da0ab6bc7f2415664cd7055e85af465c2750d0bcd8316c1916098b0b4d8376cfc4a1f92a66bc7f243e060ab3342b978941b2a1f95042a8355c2cee16cf0b2f82b7c3dbe0ddf0f1491a94191e6d572a268238411160d8b392b8322c171616db05ad8214c17060b8d1c3f5b55e3e060daf2c2b950e411160d8b064582e2c2db60b5b042982e0c171a387f06479c95ca872096104458362c19160b8b04f58206c2db60b5b2a0b5c95eb0ae0daf2a2685d842cf2088b06458292c1b56175b0b6d8314455a20852ac2bc2e64eacd6857af1287f24156608550f149465c10a61f9339cb91e5c1916081b0bcd8f3fa8f2f1f030b2d82e0c10462cd10b665ce5e3e064d9706458206c2d9a08232c9282e0a9b2f1f030b2d82e0c104616cd060d97c5c1516170306cd821f2a32f16db2a1a8276a832f1f0305c19931487ba165aa74bc3004110616590f2c825641b2e) (ReplayFast.packedGroup 6 0x883274f879043cd208310b449627c17921ec905a187e7410ba17432c3c79206180261bf06a8963bc3c81f8818400aa205e10298818b40929bc15ada88184008260511034a6f0fbb7c20781021f1d0fdf831fc107e1fdf318f70207be0246250fefb9404ad39df018b9a832d4122ad70129eb87efc18fe083f318f75c063fbe569d040d8306c1436161b064582a2c3d16098b049d87f6c10b6163b343582c0b6603569d040d8286c19161e8b049d8216c13b61fb3242182c0b3a03c501052f824fc3fbe168f0b1e87c74ad3a17157280c206cb8320a1ae280c20043e060ab33a1f87e6418b20a590b4b87cdc199e09cf0b1782cbc115e0d010b418243c179e093d0b8a87c74bc8a5bab041282f8c96fec401650096afc16da40bf5300ee80410160bf3153982c0b7403240705597680617aa17d318be7a806156636bb238b7280618021fcf05a883544bee60c2f3546879041062ac011bc8835ec2d760d870ffc963bb58030c751b4582fec3ff609bb0fdd8791c2f0e1ff90ba271006180241ff0f9697dcc185e0a9d3546a40043c82368b0418837ec50ea0db0c800c3004153a7aad35469c0e46f2267c50f20835ec16f6177b041885aec13760bbb0f3d8591c154e0a070b838229c19ce65ff2aff87ed419f21f44aaffc5ae42df165ff84148220c15f20cc3337182d0c100a589f274f879a283ff08290fe796afc2c62677f0f588a4441af60b7b0bbd87dec694e16bb04dd82eec3f760d870b2387f9cdc8e7ce30f0b85a1c2f8e0b450bda87ed414ea1e350ffc956742df21e69064585c142cfa083b04f98234c1965677f8f4c836646d1640250b5c8d29a96ff08830f89986fc94fe0c7504ba8da2c1bf60bfb0ffd85aec13761fbb06bd87e1c3ece1e470bc3919fc3f9e5abf0b1887d142e8a08f90b9187fe4b8b20c62a33fc7cb4bee60c2f054e9e5a294ff0c0128df87dc4181217c1070482d3c90fe1f2d323f83554e381647f855982ed43e4a0c0b175d859aa90ff0829044187c4c3f9e5abf0b18937ac1af60b7b0bbd85aec13760bbb06fd8241c1b0e16470ff38211c19ce1e6906f4878d4d09617450fa285d243ff2172304848318cfd3e17430b6a87a12a37f4d3f335f586fe1b2216510f288253c3f9e2b9d186085d54a88566bfbf9f87f3c957e5abf86178304c6ef54abf8441858c43d620d7b05bd85dec2d7609bb05dd8361c2c8e16670b3d85a1cdfc60b430b9185be4168a1ed90ffc502fecbba584abf9fc7cb4191a66e3040297dcc185e379106bd82dec2d7609bb0b3d8208411f20dd905a783554176a1ed53144534fe3f6a0a95044a82be419f20b4f0fa79d8fc3e5a0c8d0f28820842cf609bb05bd8de44bee60c2ebb1fc7f3cf87e523f0b5d8591c3e8a163106178b05c6ef5523f86bd8a49c2c621eb0be1fc36442ca2094f06aa8ae72e87f4a6f05df82b5c1abe1fbf063f820fc3eee098f2cf1824f42e2a0d1d058e85c74113a0dbf04df82094d51a703939ef9af7e152a08953d2f5cf7e18027c5f0bc082504191a1e5138af9c37cc3be0c750f4c8da2c1bf60bfb0b5d826ec14f60cfb352f5877e105208830f898de441af60b7b0bbd85aec13760bbb047d837ec154e167b05038219c1bce0ce737f18208418c60dd905918248cebde082906d4923bc8bde0bdd05245c37e11061f1326af8de441af60b7b0bbd85aec13760bbb05a385b1c2cf60ce737f18208418c608f906ec8348c123e162504f29697a9abf0c751b45837ec17f616bb04dd829ec3ece1ec7372f5c57e10021f713a4f92f3c2c425dcf04645b97e3e266fe304108318c1bb25cab3d2fc247cb4bf79af04cf5a97e12120c493a4f8208411f20dd92f8a5f17e180208830f89879041062639f063a825d46d160dfb05fd85fec2d7609bb05dd8231c3ece1e470ba395e7cdb220c62abcfc220c19861f430b7c826e43c4a099f06d29e6bc123d639f9bc899f141af60b7b0bbd85aec13760bbb0f3d8361c154e0a070b838229c19ce7a9f0ffc93a7cb1dd7e9f8b5985dcca1962afea74fc220c14fa0d513e128a14ca5dd7a9f841487c4c16a2649f06319827cb13e09090f34829f415aa09e93a4fd773ca93f1f710ba45927e11060cc317ca85be2b13f0829044182c8c124665ef304fc220c2e467e6ebf8fc263cc63e6f1f84da8e7ccee3f0bcb0fe5830ac19161e8b05c5820ec12b61f3b061e9e73ac63f0c01041485accd1de1fdd059e9f2ac137e5e25068e82c741b7e25bb041282e64e0726a8d1bc8835ec16f6177b0b5d826ec17760dfb04838361c154e0ba70ff3859ec140e170704338379c3df60ce705ce9dfbc3c824fef05a89ed143cd216892fb187b243f3a58790f7185dcca19616fd320053fbe3ff261eebbf7c3004105208830f8985e043fe20c8d0f2887b2410426fe306ec8318c1646092322f79d7be3cd2161932f7c24643c3945ef841485acc1b520a7d04ae9e1e411e61ed2b0f7c3004105208830f209cbbc3d921ea10b4485be43cd20cc3053e8354474e61638b977c2fc4b1dd52ef844187c4c18c616390b9185be2d9df178b06259d3be1916098b0b2d824ec2c7679ceac77c5ae4839568efb1b79803a91df16b30fa8829f474e66fe304f48357415e61ed2a7b7c20a42f12098904cf879a412d21f51053e8f28474e6536fb3e58247ac6df0c01041483474163a171d06df826fc4b76082505cc8fb046f220d7b0bbd85aec17760dfb0f7d9f002fcdf0b2305d0579be3db208d106468a252ecdf0abb06dd85aec17760afb0bfd8b3dcf4014a6f8f8e9c1dae4df09bf054e836fac4df174d3cc783474163a171d044e9f63cf75e646f84da8e7cc1406586f85e587f2c18560c8b0f4582e2c1076095b0f9d9e73adf5f44ab2a6753ebe10020a131f4399d7416420dd0bdd7deabc58626d9504b382eec2ff666aeb1d7cc21ce91543af840082224af1e322f2300879943c42584eb2d7c24341a7a6d10bcd7da6bc2fa6567ab4d7c2acca66e08b3041d828ec19161e8b049d87ecc17aa0bb505aa9b33acd5f08251b45912aaf55f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93e1849e9f4f5adc227dae1f0c20043e06c8e10fcc83164139e0b2f045785a0c185e0c3d517082a8d65c2f2e10487bdb843f9e090d54f0824c4d332082523a76a786dfba54436b7085c0be3c341f7061683134149a2515173d837e42dc60a873d27826ec11a2167b0453835b43f3a0820fb70d612d6dc361f76b70c5e6c3f36085b064582a2c3d160bcb04b5824ec3cd61f5b0425832ac14765edcf970c7a55c5c1b2e18bf285c54121ee2e18f9eb738345c39ce17ca085f942e2a9f810487773868fee5fbcce70c7f3c121af4e1061ebe384e381f4e18bf285c54122a090f05a79e8bc1012b3612d9c7e387ab02b5816fd09a664104a4c5923a7723863f921f036bb0add841506c761049e85c55dac2d581773085c0c16066d210bb48322c1596083b327885d236ec37df7233b75d8786c2c761061eb4d849011c7618b7a87cfc157e163f0b4787a543e7a47f72fde96ce4d4eeb36184cc96caba6c316a376b0b8d8674222e7328c770d86127a171542b085a8ddac28021261e7b58610021f030b7a87bd413ea0df505fa87cfc157e0b010640ad9830ac31fc90f819f2acb7560a83773085c0c16066d213d608322c6d760acb0bed820ec183217e9065982ed42e92172506697b98618b665dd04c5b7e05ecc30ddb0fc96d9861546508aeb30c3474163a171d044ea89842dea1f3f055f830fc2c7eea61a62c8209594c35d4f3d569aa34e95e36670f4a90bb4aa99a261bdc5b5e85bf42082505aea5185d0c21e9505c78363c149e7aad262c9553494e5946186008220c2fea1ff50f47828fc3c7e1f3d2ea7820b3d0c308830b599eebc1aa61753052782dfc15fe7f6305cc9aa34d6a58061840082df417a65468efd0c273c115e090f0fe7830bd1f434c590f4a82094e95dd7a184a4824f42e2ad3a104e7822bc3f9e0c2f262c82094e95e5d4f3d569aa346cce0d3d2aa674e863f926cef4010a4484b0de99a10614a96852b41dda18400830ec3c760a8b05c58232c1b961749374687d232b43d0214b9082ed34b430cfd4050a8a848b160c8b0be99f4db33431fc90559826a53542a2a105ea85f4c176a0b55047485d54dc5e6c2f04818322c10161e4b059585aac2f56165b211782fe474227b2d0b8493ebc147608b90f458276db543bbc105c966a861566a2a10fd9824ec16760c8b0f45820ec12b60c333d9668a863f920ab36f9085a8c74227c810b2d8796c12b60d5b064582a2c3d16098b056587fac3d361fcb054d83675014209a978508282c2fe60bb505aa9b8bbe1431fc905598240c11d26ae905da93eac8a1980a18fe4830a419fa748aef90c7f2542420bb55990830a52e420cfd22c5aff04e91597218fe482acc3f665037049d82cec12060c8b0f4585fa41596514f0ba485c94d335b3218fe4a0c8416aa09a905e58322cc75d83218fe482acdf2421fb3049d87cec19160b8b05658266cdc5e0c2b3d3b826a412060b69046e85d23f2430ab344908322c13366e2f3d3b85fcc120589218fe482f2c135208e967e06448611d6bfc105756848610021fc9055982cd5a042822105058302c3fe617d504819849410760c3b051d878ec19160a8b0f4582e2c2d560bab0fad8276c8b160dcb0bfc82e4cd5d217690ba4858842dc2401b0671608863f920ab30fd9824ec16761f3b064587a2c17160acb04959453c185609a934cd833c4e65e545b2ff46e086180208830bfa82034147e0aef05a89accc7ad61e6ce810c7f2418521fd5060c940dc120580218bcd8216d7f830c8b0f458596c12760a3b3ce773f0616fa0902c7e0d849410761e3b064582e2c10d6096b06e583094875dfbc1ece0bdb0377830ce334c887d6c1ba60a8b061d822cb178309b51cf982f2c3f960c2b064587a2c1716083b04ad87cedf981ddc1840087c0c94de1ef504fa82c041902569d38798206c14360c8b0f458216cda4209156b80767063e060ab30f418260c18a60a530b298254c1b660bb30b1b8303c2d7e1fff064187acc10fe1f1d06d1858f4f7f25a7705997db072882b4415620bd104187ad1410559b7304136a39f305e587f2c18560c8b0f4582e2c2db6083b04ad87cec1166fcc10f8e8e1ac3f25fcc185e787f7cf39ddcc1c46082f3c3f7e0c7f041f87f7cf95609bf2f1282c741b7e08253d569c0e4d51ae8c10bf29af7b3183715f04107a3064c9e9d0104a49fc7b11831f1d6ba0929bcad3a081b060d8286c2c360c8b054587a2c1316093b0fed8216c2c766d21058182454d0d5d741840087c0c1b021f99042c8316414b209cf0597822bc1a02168356a085f94152a08952dd582d3c3e9eda017ca09c704bee633b704ea8f01dbf021f92d6a0fd5053a02094952207d5072a8217155ca08243b2a83f9410fe797dcc185e08252ac77e507f7028040dca0c2854122a1f4f05a7a2505f7029f80c4a0c7f3cbee657cd0617745061546760d29748e8442cb61e5b04ad8322c15161e8b0475832ec3f960b3b1cf9929bc3f7e0c7f041f9512c163a171d0549836fc137e08253d569c0e4d51a264f0bf282acc152a0895048f8267c3f6617d305ea8582c176a0cfd05aa8f2835883162f049f929bc177df4418b2f929db688308010f40aa203288308010540a6203488308010f81be2041b021f99062c85a5c3e6e09cf0597822bc1a02168305e787c753b02fb814fc0a01070f02df81380487e4bbf03a601055967e06196a0a15048ab76043e9e0b4f04a7820242f8a16d9046aa6e050f0365dd26ce7ee0616da7d3d2d5f87e4b370316b3055c85be4190e0a870b5d826ec3fce0cc70fd298fc415a61f930bb9837cd7401dd8184718ec633b031fcf38e082014bee60c2f0412a86036b03179174c0756061566544337ee87e4c2e06085b32ee87a2d74020a3b362c7a6063f920c293f219690c86927c4306d59977419166d20d0c0c2e64153a7aad35469c0e46f220d7b05bd85dec2d7609bb05dd879ec1bf60d87055382e9c2cf60a070b838229c10ce0de70f7d8339c3ff2b2817240a8a0365031ff13bf785f24167a0b9cd140c30041052) (ReplayFast.packedGroup 6 0x23cd04fc779c63f920ab304a4b71c43f2a0ccf0f6f8377ccb4e0aa31d088596c3cb60b5b064582a2c17160acb0495859ac2f360d6b06c5a09c4152a0895050f9196c126663f4c138de26cdada27db046f771c7c0e2b7b10597822bc129e689b2ef587f3db7a25d9b06178859cfa7a179b0fcd8216c19160a8b0f4582f2c12d6093b0f3587d6c10960cab2f6e781c6112ab7b104008340411021f4f34cca3ec41916178b0b709d5a31f630bcb04b58ef3b6f6345f732d375ec610520b511b6e835ecd2020b7ac3d8c7f24105294415a20ab105496217750fda859d43d2a0a95044aa52c59e62b4b175588263c179e0c7f0b778247cbb9e4c870b5185a4c742237bb2d4e8596c12b60d5b213485ef419161e8b04c5825f41256166b04cd85e6c3f960a6b167f9463cda7a5df504df836fc6bf6726f05a88de44bf8a0d7b05bd85aec13760a07435892fdc3ee2176904f490b3b0d630b25043e85d2412d2090936f47aac610021f030559929bc1b461f99042c82964121e1f4f6d0087ecc12760d3b0f9d8322c15160b8b0b35835ac185642dcda58c58f4127a098eca58c7f7c2c7abf30d258c30f57e6298b10f6f8377d4a62af30cc58e42c5e162d0b10457929bc18fdf0b18597929bc3f7dd0b1e498abcc3216380b1253782cbc115e9730c058c7efc18fe9730df98c297c3fbe760d609895a735e63f7316798c333c94de0d5efb98e5cc4121e4a6f04c765cc610021f037e98834042d060bcf06d1bdb856dc20b0326f88322c13d6081b0bad85b6cd73a1e0d3f2d8233411daba00fe98d29bc2dde65a705518e8446b4e2ba70b2d8322c2f36518f369e8fc1c919da53184a4b24c43f920ab30fca82154199e0a5f0f149615b926308010f81a38c43dea09f50fef9d834119ac131840d8286c2c360c8b0f458262c1276163b31fd822cb1c6308010f818220c1732e0317818929bc1b461f99052c8340411021fcf04a782d44ca9a8231377c82d3c2db257631b1285d0c3d724a46c118c7f2411a6f8310b8182c0c8fba17695a1887c94d53a166ada18c2d3cd33616d9046a9de6c3efa5d7306177e0c63f36085b054587a2c1bd6084b050d87834d02df03185e785bbccb4e0aa332a6780c7b7a2bfd105518368cca9a16eedfe8c22cc10021f0305599969c3f320a590680a5f44cbce179acbe8c5c0c16061fbd16fd8322c3e9616f1198a76f4610760a3b064587a2c10b6170316fd82c0b67a31f03055987a0c13060c5305298594c12a60db305d9858dc181e16bf0fff87fbc187a1f33041d830ec14761e3b064582a2c3d160b8b044582f2c12d60d2b0f358216c1b9663f50b8182c0c113e0a950b6ca3b4410fe5b8d062782e646c4a1e39055c88e7b1da31fc9344d977ac6d0232dd06bf8aa3c19fdc6d18f8182acdf782174d6ea887a0c13060c5305298594c12a60db305d9858dc181e16bf0fff8320c3d66a351686887a54187a63ab352282a8c104a0b990f9ea094485fa3bb9067f8eefc1bf23b7704718216c3fde1e8b0b6c828ec113e09150f9974346189e0c99049e85c54c8721f330551820ec14761e3b064587a2c17160bcb04b58216c1b9617030412b2d45f6a23b77067f7ed463f92169d3a57835fc3f7a498b04d472d463f920a95044a8227c10be430d1427826a346a30d1d058e85c7419feea6106bf775461002e8516c28bc54592a2f9510b40878dda2a20d1d058e85c741baeea610f6b7e5461002f44175c882604141ee4513137725462d2e1f3775c87c5463eae0d7775c87454610021fc97a2887c4419220aa90f1b858a41652dc510f4a830f514a21719045a820943e7a825106eb835f594a21ed71dd79785c742208930f2d882ec13d9ca518f4eb604314a3082505cc87cf504a20dd71dbb85e6c779a4382c128daf8c2d3a6a772d9577146192e0c99049e85c54967a80213a1e7d147e882eb9105079e63dc8a317e50f4a82cdc1932093d2ee79b96bb0a30c370ffbbae43d0a31fc90559832f4157a162f049f82cfc2dfe0dff7fc8b01462cfe171d5fc87fe47f722bf91861eb7e461c06179b0fcd8216c18b60c8b054587a2c1316165b0fed828ec1bb63a111f287ee461a3a0b1d753085dfb37234c5965307ae47e882a8910b8c8226419320a99045a85ad4136a39f305e585f2c3f960c2b064582a2c3d160b8b0525836ac2db60cbb04ad87cedd3220d1d058e85c741406c7613dc5aca44b0dde991de48a1a4563227b8b59488951b632308010f8185bd43dea09f506fa82fd41b061f3f055f82c0419020a830b47830fc3d2a08250f4e93164c1e61fdd28458a45b0d238a910b7a87cfc157e163f0b47830fc2d3a8fa0c548dee2cee3eb29184e7822bc121e61a904a787f3c3d2a08252ef56f2470922a4911ad58273c165e08af0487986a4185e094f0f4a82094bb35a4918b1f85a758ec1849185598eefc522e08930fd999bdc695da891840087c0dacc2d6114088836043f320859052c8273c165e08af0680822058222cf110b4e830bb9e230ab305b68eefc5a2e08e30bcd87e6c10b60c5b04a78322c15161e8b04c585f141796096b049d822ec3cd6084b06558376c3f660c130fbe87e4c1546cd110487824f485ba64dce688c7f2410521e952e2689cdc59ee0c870b5d8241c2d8e0a67100885cf417a6160b05ea87f543e9e09a9055c825a43cd21e8906188c58b82231e9d0fe7604473c22de115bb06f846fbee5e24ef08c5a742c7d9e11e30887a74187e0c3d4708df4f5a6c250251bbd7584787c2a011430885bd58c230c3d70086184610021f030559830f4fa7ae0110f9f82afc16020c810541bb5843f26085306098ddec187ed8110b4785c54522e1fb3049d8322c2f160d4b05658266c2f36170305819e894c1e20ced069885b83b0231e950f9e824348fee1e2d161896ce4d4ee166704cc8d12bc0236d3d2f1268046139e0b2f0457a4f84121e1e95061eb6f84777e08e37dc08253c154617c52e268ae9c59ee2737064385aec15765272edf0ceddc2f361f9b1ebb8322c1516093b0fad97dac19c5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b04238330c2e861e510410961e45e161f710f74838242f7a0c7d040e87fb42fda1e690f878240ca1966de906f482df43c9209a9043282d556e520b590b8787a143e8a0d7506729eb8b6e530ab32ff487ecb2e536f010518820c440a64f833c407eca6197230fedd94c2aecd51a16bb05ba8ac0b56530c0104418272415f616fb0f7d827ec2d7609bb05dd87eec157616670b3d85dec124e33811b3382dd58a520c4d052682d0c3c821e5137f1714a61802088304168230c161a0b430f2085c8c10623892c494c300410520a4104b8835c42ee21e0f0b9b823dc15ee0b9904e482bec2df609fb0b5d826ec3f76166704338249c15ce4cb2d314c5c742d8a0ba32d128fa6c53563b6b30f57a8a6db220882d514c20a410ea1e7505ba9d9bcf4020afb0b7d87bec2d7609bb05dd837ec140e177b3b39879a598530d512cc8630a6b496632afa14c9a743c820cc33ba9650a61802082936888289c2c4e1e272ea785aec13760bbb047a821d43cea0abb06fd8281c2ef6578af014c300410520c7958248290410e2097106b882dc42ee21f17065b859dc16ee0bf704078583c3c1e1f815de4929bc11edbbc98ba6a45241b6e0ac5061ea2125b39217e50b8a82854122a1737043b85eddb0921f3d057b8c79c121a0afb0b7d85aec137616c70b338219c58621e5d36359e5c42da60875356287b93b39380214890961bd729296c90b9bb61243e7a0af718f38243415f616fb04fd85aec13761fbb0b338219c124e2c31268c878b42f7a0d1d0b8165b26126208256c2482bdd369217b77464bab2487ee75a6f564c2acc163aacc91d0885a8c3cb6095b06ad82a2c3d16098b0ff587a6c16760a9b4e64c3675d99380610fd96b327319208777c6485d55064230874ad082c249d160bd36ed09ecb3f1930bb50f6ab3523b19317d53b676632618668fc0f464c2a8c586246250b338799c12ce0b1d0b5d826ec17761ef706bd8231c3c8e0b87060b87fe5ce920bb50f6a975ccda960975047c82693ce931fc904aa85d54174a09a94ad082f4caf9d9b49849283554bb9e0bb50f6aa7524586208630b3385aec160e0c870b1c85be55a920ab9043b675275a92cd49043b6b52762921fc8e6a4c945c15720c8715a382b93aa930a8b04c587fac3d360a9b06cea0184f901b9498fe487a54152a08950b9b85edc10ee5dcf58a4d9f2c861a09a8c8a4c5f156c9217e50f4a82a54112a17370bdb821dc1932093d2ee7b612412629b08db24c30f51092d849057b8243538920aa31d0885a8c3cb6095b06ad82a2c3d16098b0ff587a6c16760a9b06cebf1242e6e1f3d3cb87f126a8960b1d6e24e0184ed9d9c49dc2483474163a1ef705a893b8c586216670b5d835ecf2d1a4498fe482d5413520b0934e76e126cb4e5e24ec24c5c75c6c265a724046a1269012802128c762126136a586f1cf96c1278da208c5066282b143d8a0db50f9a82ad43d6ad009068e82c742e3a1f1d04c9bb0250711b789f8f0907dccee19789aee7b6e23cf1308830f6c823443df21e850f5c94a43b7130801061982224af1e322f045982bc410760c8b0445825ac17021e2104b260e275b1216ef0bf78207c3dde9b9104f76b6261106dc8905e782efc15ae0d5f0fdf831fc3eee1fdf04df836fc6bf6087f05a894abcf55a6a8d3e62836c41af60b7b0bbd85aec13760bbb0f3d837ec154e167b05038339c6d168a8904c7ad2c5b512ba890fda859d544127ce3057c8344cbfc1ba89d5448f39bb51309410f6c832353181aa8986009ea7c3c818a898600820a43d2a654d2f379ed143c822911324f879a4b13e5b9cee44f2824110616b37d04aac2418a60d5305a987d4c3c6e0a0f04578377c157e0dff061e82dfc15fe0b512ea79aa342c620db106bd82dec2ef616bb04dd82eec1bf616c7066387bed9e120a4f0f4a9d0039e13c7093db48327cbb9e9b09062f82ae4186a16e4e384c2a54112a0c9f062f9773d361308892ce78c8bb5613f7f147f89bebc895651130fda82a54112a51fd0feebc4242c6232dd06bd82dec2ef616bb04dd82eec157616670b3d85a1d4412554d2b52835fc1b1e0d9f0b3f830fc3f9e175f0fb89773c645df1098fe4833fc171e0b9f058f8375c2dee177f0b1f829fc11be0c2f2ee78c8bc1866090d0678822cc185a083b0b468322c1796169b3b717e827d4120b7f057f9753ccb5dea09c7f8912adbfe1ca09844185acc12c60d6305b1825fc4d1608fed104c300411061e413e7185ae41a2628b70f7c7b026180208830b5985fd4101a0aef0f1f828fc107e163105a8ae0841b620d7b05bd85aec13760dfb04538da2c12da16f3224b7402767a2eff10b7a87d5c1aee09cf0b2f82cfd3fe1dff1869e947f33fe30c3d5bd87bfc70f62174d061eb17c31fe31775344d7dfc63d2a0b995cb89b365d7e22c31244a87f3416ce08f9063d8da04fb35ebf1b60489cdc190e0a870b5d826ec15761e7b0b23859ecd3c617cd06e6a77c43db23210cef8c30043c8216b90fe882e84408a1eb11c738f2a42d121e451873717c610021f036c7887bd413ea0df505fa8360c2eae0977052f824fc3e7e0abf05808320415060cef5b30a7bc58ae2168ecf78c252585e21775044a87a7de5e20c3f212c87a746dba090d3f8c835ec1a7a16bb0b33830cc1112728d2a00835f42c7df2f1ede8822ccdaf617d3049d9d42dd401c2f1b44d977acbb360c3f0b1f8859cfa7a1f9b042d82a2c3d16164b0b8d8212c3d9616e1222e823241926524d2a40763c761e2162f197085e6c1916165b1d089969b61e308014fb8b2dc43d021ff70507826dccb4e460f62b882cdb3ee308010fe482a042e220c910700858a4cb4e1e931d088596c191609eb058d8266c2f36160d0b8182eb410f9cb71ef3885acd7ae21e7304578377c149e65a73fb182a8da6c251fcdeb8ea5c52ae20b2f04279969c3d2a0aa369b087cf4d7ee097ecab8edec4129e090f62b8c7a5417321f3d5cb8ceee45fe227371c848e45b52e31fc9055987e5410aa0ccf0f6f87dbc191e1e9505cc97d6c912a) (ReplayFast.packedGroup 6 0xb0390f28a4fa41576ef99045982f4cb555b039840082435fdb2096971ec8223c186608b3041d858ec1916098b064d85a6c2cb60aab06ceb2f64178a32dd0b18835ec2d766de93415825f416f2c499049082b7397b31ed5043a82ed42eaa170f2fe2948abc7b3082956ec87b5410ea0a3505da879a42eaa5fc50b876b7662c62cdd984148220c13620d7b05bd85dec2d7609bb05dd837ec120e16c70b3387f9cdbd208a70f13879a4fd3e0c7d0f36835b42fda0ae30616972ac1685fed98fe4826a42efa090322c587a2ca06e0a3b37ce7db6618020b750fba87ed42cea1f3d0f478293c1b1e5d4f381596964d51a338106bd82dec2ef616bb04dd82eec3cf608fb06fd8241c3e0e164705a385b1c154e0a670ff3859ec198e08a70f0b8271dcab21e410418829355eb2ef9905d0832cc11a6a0d906a88220c121a0a7d0616835b4c13e3f94d06cc20a411061e693f4f977a4121a0b430b91830b35eb30c010f50add6416a2ba58dbacc7f2410520dfd069e82434185a93590fc4879a412d20a7d04d4bd5642efa1e1d0481827f41be65036c9acc20a4110609950f12859241232589f0f0e82d0deab20cc30fa187e742f49f5598441830b41ada09231fca79566180217810f2882c3514b2ca590bb282d956cb2082104148220c1a7a0a490518824657cb20b4360acc3134185a09230f0e6f96611060cc30f618270cbbd20c2d04b687fb4e921b6598414834f43f3a0a4906b6828c41232da595d2cc7fe48fd1da59844185acc3dc616e335ee729661a7a1e48c52cf5165a4b20e0904ca749663e2a162504148220c18ba1f9d0604879b43cd20a313f4f82c64bbd217ed05a1b01641859d45984148220c1042ff990f8a8589520b20c2d062682d0c3d8609c32c3c9d2acbbd20a7d3f4f879a320b3088337f189a7580b31723069182f93ff3309950fec87fe42c624fcaf7ccc30043c820c2104188293589321e3930ee65e661052f0b125378263c137e086f041f831fc173216c505d182c5498d691212c3783474163a0dbf544cb266416ea1675064a85a542d92338133e28267c123e0b7b04dd8281d53321e6906f48f28418660b55045982ed410760bd51c5d6a6661aa26a90e4ccc30043f92082905e29aa34670267c50f20835ec16f6177b0fbd820c42d7609bb05dd87eec120e0d870b2387f9c140e08a70f7d85f1dc5321ec906c485a24133e1e6904b48354414fa7b453e12826a4a6de16eef14cc20a41592085d040487e7417e2091f0f34837a4fd3e3ca105aa82ed43daa45174a4cc5acc3de61f73057a712661002083b0b1d8322c1316088b0555895f351330c010bc08794586320b3d064687fc4178aff18d04cc7cace9de0aaac04cd2ff41165ff1984148220c2d661f130fd8835ec16f6177b0b5d826ec17760dfb05d3859ec140e08670b7387bec173aad19041087b24133e1e890f349ed1414fa787904ae87b0c90e5c31985ba832543f62099f05bd826ec2cf6ad198619822cc1076163b06458262c11160aab260969467e2324c6b046285b148d561eb706379969c15460da33a0c821bbe2330c01044183474163a1f1d5a0c87ebc12de0b6f0f5b821bc161e0c6f053782e65b832178105868794578320b750fda9d84cb4b233811b108313416860d7b05bd8330c2e8616bb04dd8bc2c2cf6081d0bf682084199209f136f46f066b8e66e92ee0cc3004121abea926888293518331e4105e29aa3368330c01044185b1417460b154010a4484b0de7b8b4494bdaa5c03217f50ffa878fc147e083f041682f14ba9de019c4f4829fc137e0b7f06c782e6557d21ff10f869a1cc1af60b7b0bbd85aec13760bbb05d38219c3df61e2706739224c1392082d0bee82e7357d30c0105e29af8d47d21e4169f4c2aed27d316bb06bd9a1cb47d308830526820c42f620d7b0bbd85aec17760b270f1382cb4105a78930b868248c4d39e5e986008220c7d821e410418897044e2616bb049182c9c165a7892c4f4c220df9d208f505cc836643d32368b04c78293c171e599906fd82fecb4b26a8d0b5d826ec6cce0d7b0f9385a9d95d24d11068682c34168640250491820c4143a086d06d872ba6180208830626829344d3a1e41102985d0c5816081d06d87f3a610020c010559a85a418fe098f06dfb1da501d20b75064a9aa34133e1e410610830cc1166083b0b1d8322c1316088b0bf58326c2d36093b055582e041b3a30ff0b9cbb32301d30c01041482f1467026a8d33e285dec3c820bbb0f7d9d6436ed30abb5d9485aecd4660c07661471da610521e510ff88323506d209b10fd8828c416eaaa290be482bec2d760dfb05d3879a4173a59eac1b4c220c2d660d7b05bd85dec2d7609bb05dd837ec174e167b05038219c1bce1efb041085f241392169578b482e743cba165d04e1833cc3da5f1698414826249ede1e693cc885bbb42d39ea95fd482bfc121a0c016d3485e043fe2b6694b34820b5bd527612db34da60c16ea55aacb34c220c1646269d066185d0ceea60b752489769a616ba789104f7bc9a4105adea918f57c9a61802e8690b5d82aec1b0e164705d38599c3c821ff905ce826842d420da14234827242df609fb04dd87eec10ce09270573952cb08d30809058f83554176a1ed523f47a1a61802088306bd82bec144e421905919434c16ea17b1313985a8418624024dfd4c30043f920829044182d74121a78915f54820b4cee20c4d0526a16a43c820abb06dd85eecd51a16bb05dd87eec16ea0d7b057d87e9c55b617fb0bd385f2410861f4305ce87dc410120bf1052e879a42f7a0de90518826a413620d91067485d5416aa176ec2d4c220c3ca21ff148d489a7419866fe33ba9859ec16ea09bb05bd8ce03235308830f898210cb1820a632ff18219b7d535d4f6f54c2dd48fed9ea9852782e3c121a942905e2beaa3ed530a2b0b15b5aa619160a8b0b2d824ec187679cec354c5d0c4d39faa9860087f24105208832ea796964d51a338134c1820b41af60b7b0626829342d7609bb05a18790411f60dfb0b2387f9c122e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36c3200d9065b5a8b08010b6d87b6c13b60c8b054587a2c12d61e6b06558b07b0a8b1efb3a007e517680a9728dca2df12c9679d9458fe487c0c1566b0450f418260c18a60a530b298794c12a6163706078583c2d7e1fff0641835bc2d8a0ba3058a85ccc10760c3b051d878ec19160a8b0f4582e2c11160bcb04b585fac2d361e6b06e58e7cc9f166a450ba683474163a171d067f835fdd88a0c290bbe830f48b15ec4584008ea85e88a0c3d2a347d1162ffae4450627824350889e4459475a25e4b09e08c8c222c2e643e7a7891778287fbc10be17553c008cffc1212ab28d822c20043e06f3050b7a8360c2eae097705bb87cfc16020c81054185ebc2d8a0ba3058aaae143fbe1f1d0b1e95a7410360a1b064587a2c1796085b1cf99b483570b174d061ea3614187e171d66c2a010415661f19044c8e7cc4bf6340131ee8322d7402083b362c73616fb968e10c6c2c7cb5630a1f19044c8326473e634010b478322c3d3a083b0459b26142c7e0b1d148b72616121aef05061987a7b630b090d50c2858fc193ae284d0c2c7f2415660b1d3e9eb6c143f2608530fd98584cd322093b0b9d8322c13160dab0b358266c2f36083b04d582c0c2e060cb30bfc99bdcf4ee17690fb49a66c1c0a0d25207978a161566eb055e4287a7c18668098de42c2195de0a168f644287f2415661fb3049d834ec19160a8b04758266c2f36748b0fb58240c18527a7705da826141069c885855987ecc610e093b064582b2c107608b3065982374d3360cf1477c77c16d7fa0cb2cf82daff41165ef0586008220c17320c950f9e99fdc8fee082d4b9482c8c149a1e7542d4adda43c81db05858e8304c8679eb0585e982df48a127b0904597cc1610021f037a8287e6410b2164f0b6282e8c162a75ab0f9582aac1916098b0b1d830f546f1f505840087f25c00a1711044887c5c3eae0c370f1b838042e02162905cba51042d8a0ba3058a85d352c0a0c3d3677931ac19320a990570a17e43f26ae0533f882acb5c0b0ab305f9822cc10760c8b0b2d9bfab2c0b0d1d058e85c741bae1ed76a0285c64193216b505018325d09720c010441824343e7abea93c4899dc49a221f970591829341c0a85a905ac8790418ae6a8d0b4aad0163cea738cea02c300411060c3d0486bc014ed9e0c9705cc87cf57d526771268882c8c149acef8f802c2f4c16fa08b311399162bc00b08010fe4bdbe410e20c710538879c41aee1ff70507824043e0216b7544085b1417460b150ba6830f500426cef2ee7a3be4166e89f9054c82b850bf28df93b84b57e419ee1f3d0f4e82434f4d6b5f9058e87ff42dee16dd5f5485a349a218df98b4db93e43d35b5f9ad8497dababf3171d0fc99f45cf9027319368b617e63e0609db0f45832ac14760b7904598588c860189f9a63583474163a171d0b7b833dc17320c01048687cf57d5273e3041682934189acef9c2d4a30631df30c990ba47dbe6de3ecdb9049e85c541262caf97e7c87adc2d8a0ba34010961bcf956aaf9cebcbfb6395f34a6f043782e8c2d8ac9792c379773c3d160b3b4abc9be2bf9f3174d40bc931ad004291213677961bd09720b1d0b8e9773d22f2b8f8f27cc322c1516083b0f2d834ecf39db8f9ff6c87f2418529d79487c824ec1916083b045982f4ced9d90f98559b0de5e6f24109055985aac2ed617eb064d85a6c1b3ae7795bbc922241205b779919d92315b5428060f3bcc2005e2f217550bfc82ed4803616e10f8482484ee1209dd0619820d3e6f316db04ed8322c3d160a3b51bcd1b241165c3798400823247d1608f16ebce55e417019d798400b25e43d160b3b5cbca55e512f228eb20f4655e611160d8b064582e2c10760b5b3ce76e5e615960dcb064582e2c2cb645cee4bcc5a2ce269897986308fa2be2f3fed90baab6324176991799d0885a8c3cb6d54906ad605e6118a16c50f9a91aac3f5e096f05b7bd9e413269ff0fb3cc7f241052d84932d3831bc1a3a0b1d048682d4414de16312ea796964d51a7cc506d8835ec16f616bb04dd837ec120e16470ff3859ec114e368b5edc826bc186ad0790f579773ddf72167567dcb21e43cd20de904d4833c42e9209093f4f87b8c18fa0d6ce43cc7f2410520da904b4aaee3a0f30c01044182355bb720c2d0526831343c820b43070491f8bdf735dcf43dcb3ee617961fcb06158322c3d160b8b041d8256c3e764ecec3dcc7f241052b3b906d4825a415aaabb9853e826a5af620b092a4f6cee63f9208290f34b37641bd2090904d4833c42e91bdb9cbc4a6323bb730883751482d0c10725c58e6dcc30f5b092a51942dc87adc2e6e16c53e1587cf411ed85b9cbcc85d3533720b152c04666e78572ecb9415c931acf7160c75047a82e643d32368b068e82c74161e1e8f05c78363c1bf60bfb0ffd85aec13761fbb06bd8791c2f0ef2b90447830cc1166083b06458596c2c62682b06d8b126418422052f95cde5a416a208b1102987fe42f720944e15cc2e8cb01182b9f65c931ac1a3a0b1d565c9cabbd97316c52c046b2e6f71680214890961bcb012f6d90f9e87a3c149eb8b906c7612e61b56d6a905d56e2e7b072ea39605c82d443ca20d510600a82e43d420bc53ce59c0ac3ff1a0b9c60c8300381730829479c828c410620d3d0524bfb6419f60969155b63ce613620d7b05bd85dec3ef616bb04dd82eec3f760abb047d837ec1b0e164705538599c3fce167b04538789c2f8ef539044787c0c1a7a1e490619830841166083b624c8322c2e722268fa9cc30043f92082904418219534721e6906f4824643f1209a90f208243502720b43709c85c3c8fc616e30fce835b3c27308050baa87fe5fc718139e0ac8220bfc730bc50b59b98e43ee21f9d0704835b43e1e949905ac85dcc1be6b728f31cc220c10426fe30f61830b45e161fed0ba2668e612d2fed8f51cc20a42d661ed50bda821d414ea1e1905da8ce041af60b7b0fbd85aec13761fbb047d837ec3fce0a070be3879a41aa2b8390b1a988ac2ee6170f0f3e83554ededb83985ae85923b073) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91958bcd8216c19161e8b05e58286c8599be958f8e82f3d3d2b09117a8a7ba5618f216c57c4a82c743e3a0c2f05e7bd4542f421e111e178243c3d760dbb068a826ec1776606d068385fec3e560cab05558da2c19161e8b04c582f2c10b609cb0fa4824243f920829044482c243e9e09a904b49aba43cd209030518828d48ff1f895858a82e8d8e29d8958f2b831dc14be09df06d785b15b62a2896d84ac268c42e6165b0f2d8356c16b60c8b05458262c17160acb0ff587a6c15360d8b44bc87e341b3a28eb38059713c1191c715aca2825e30e2b4a4b2cf17ec563f967c8310f976c5611d60aeb064587a2c2cb6217364bc7cc563c5a162d0686968bb262b0ab306aa82d64786e0bb5070287eccc1e20a0b04817b4574b4a09031739885cb1a2b08e31ddf7d456105216b367d2822f4137a0dbd05de87f5c1bee17f70f1782b7c1a7e173f0f7f82ffc2ffe1fa90434821cdd7caffe50f37b0054187a88494a0a87a55d82a83e5050a824543f3e1f1f790ab612410121e7f2f128243415463a113191909a411ea0d7d32a799dc43efdf215868e82c742e3a1f7f0f3f8209417322ff155f287ec4f64a1e5138997b056118a0ac505f782e645fe236dd6c24879fb282b1f8f0b8aa0f94158a0bef6c24879fc16a21e9d0486879b43e4e08a70b5d826ec157616670b138b0c46ccdc0158feea21253fc9ffe58b6282e8c162a9564cff2c7cf43f1e171541f282314158a0bef6c24879fc3d3a090d4ff89accc163a0c7504ba85dd4b6b5ebe5a53785efb57cb0c01064385a1c2d760bbb055d85dec2f621fb104189566307cb96e5055182e8c742216a306d1879bc3cb6095b06ad85efc15161e8b04c587fac3d360b3b054db27943fba544b058ea73241565c9e5844187c4c187a544b068e82c742e3a1f7f0f3f82094121a5fbd62728589c137608a7043385b9c2cda0a5d05618378b2dcb95650f37a2394187a88493e55a0084d9de586f425c9773d22429d652312879fc1a3a0b1d0f8e822743efe17bf04128243589ca0bef4a7287e3c3d2a0b9931b99c4cc3fe26322ca72c7f25fdb20c2974727139616a26f5b0f3685dd43e4e37b15bc47a3962eaaf17975b282ed311cb1fc90feea2124f95680213677961bd09725dcf4890918943cfe0d1d058e87c74113a1f7f0bdf8209522ca090d7f6c830a55aca0bef0baabc5e4176a9d6575b2e2d94106aad494c6462d9615660b7d0ff98240c11666ae9041d8322c2d560c9b0b4d83675cef19d658bb5b93e43ed5ad6585a89bd6c3cda17750f938dec5e3c19565863c830f510927cab4010961bcbb9e91213e15931ac3cfe17bf068e82c75c2caaaf948b2c7cf43f1de1658441aa99592f21e8b059da55e451d608c9048687dc42cba1fa704338319c2d7609bb05dd82aec2cce16270653820b46cce166d0591a1aa354cb08830f8987e3c17326f5b0486a919412060b7d6f828234c14ba1fa704338319c2d7609bb05dd82aec2cce1627065387b9cf6663666d232c7f24121a6f5b05f7bfb6411d2176905da87b5560ca0c3305eaa7c1360cb1f9f064a98c8c3fe208090f8f82d64f3d608d3052e87e9c178a16bb1d2073e963f920ab37014a6894197a0abd0f5e85ecc2fae09f705fb858bc127e0b3f0b7f827fc1bfe09290f94859bd588216c505d182c542e9af9a5068e85c742cfe0c3d52d285e3de34a08b5048185e6c1916165b7452b8a934b4b0c9964bc8e1cc1205f9a5ecd2ba6942f1dd9a5864c824f498d5e9a584a4bc694116a0c3d26357c69612620b99655282dd42d2a171f061e87cf53d4a167f0b8eb7e433d4b0c01044187cb43d3a5c830486962441bde0d5535158380c163a177f2ea79aa349a220b230526a16a43c81caa5f85287cf580a21e9d061ea3295c54b179f0f8182435de0a177f058e8380c18b60b8304c587f8decc18ca5f45287c0c121a77e106f782e0c106617392017822cc16b2163b33b4825e3d14b0903042d87a2c14762538f852c596c3cb6095b06ad82d6c19160a8b0f458262c17160a4b0f95836ac2cd609eb058d85e6c10760d6b0fe587aac14d60d8b6d9285ad4187a0902ed92e5494144a0c252ee29bd2c42021fc55e92a8c942cfece256e9268c961002171d06d687d042c19bd25900382003ba4b1e9d1b6e9444c7d820d7b0bbd85aec17760dfb42a26549780a21e9d709285e7c3e7a892537a5884043f8a97290bbf82c74a72189258b8fa4494163a0c3d070164497f28a177ef092c2004c596f0c50f1c82ce42e3e0b8105e2825051c4ace258fee894e31c4b0c0104419afdc7d821e4112e087f444e2616bb274682c8c2d1261dccd12c20043f920ab36ca282e542f2a1f95042a8795c18ee167706678297c2cbe1edf04ef8377c2e5209b306d7b3cc42d8a0ba3058a85d34ea6a0c8f596282e65558a175f0b8e87cf5078a08df1ddf8eef44ba608e30fb787f15d78a165b0f2da671419160a8b13d9824ac3e5616db0bed820ec2e5617c30fc98584db78a0a9f32fa824945efe0a017d9476f17e18a0c3d1a8a7af163e060b83120485f0c13b627b30f458325419560a9f0b9c98b2b078b0b6d0b4ea07142cb61e5b05ad8322c15160b8b0f9585b6c12961fab056d8362c61821f930fb787f15138a99c5864a85a54153ef0c5050f62716100227b31cd585f0dcbd21e1304a08bbfca39581c58f8182f1475de1f030fda832542d2a0a9f050fab5143f260be305c185f0c75ba0d7b0b1885aec164e0aa729a082cb46095aac58f96b3d143d3ad2c5046f6cb16113a6634e962c2e65fe8a0b750b3a832542d2a5a5919c082a7c143e0b7b04dd8211de18a98c5041d830ec2c760c8b05458262c12d60bab0555ba314bb8998c5861e9b6ebd18b36c3200d87dbd118b0b5136157c3161002165b0f2d8322c15161f2b0b35835ac583dff45844187cf4cfee47f7048693b844f65cf45844182c74cc6a0b990f4ea6d143e7a27b305e28e6ac1646761318f58f16b368b0c950b4a82a7c143ead450fc9890243fc6165b0f2d8322c15161f2b06d5835acbb8a) (ReplayFast.packedGroup 6 0xf5f58bf282dd42eea1fb50b3aa83d4113a0d1d058e85c74145e082f5b7a98d2c1a1e529705d1824f4b0de84b94010a448592f21e8b0f5582e6c1676f1790bfca4c542e9e1f154c648233b6debcaf506a782e8d35ea0d0f064a85a54119e174f46149352b35eb093d2c37a008555f1caf5841490f2c1b526bcad97ac31e581ea174d5a7a85f943d2a0a95044aabb541a1e174f0467b6d5412625dcf0b8ea6c2369eb08291173820942df20c870b4385aec17760dfb0bbd8da2d41ea0d1d058e85c742f620a2f0417828c4c4e61e68d07ac30f5b6a9c0f5c82a85f3b01eb0c01044182314158a16c50f5ab75d42f3216590f2c825643d2e0d97045b82adc2d9e0dcf06978793c1a9e505b59ba85f3c3e3adcb50f4a93a5b66eb174d048885be42eea1e95576aa76d4163a171d294b775d71aea0d57052f836bd3d2acf30c6bae55d4132e164f5f4aab6d32aebf9750bab8235c2f5efad561da7e5d61802082946eaa39d418820b11054885a44112e0d370bcb8215ddceace750488a7fc41a3a0db106bd8dec479cdee758bba9ba6d9ceb4a6f0b6b639d7ea2af6758bd0b4cd36ceb083f0f8eb43532ceb4a6f05af799d618020b991778719d62d2e0ccf5bca7e9d610520c79753a831a5ea29ea75841485acd1baaf5150b348365418aa0a550f2a8255c14ee0acf0f2f85b7c18e6167371da83474163a171d0f8e8227419be1f5f05af8209550ea0ac504779b3642c62f6d52f4d89beb50eb8dd5783a9003d5ea9f0758f89837f51baa0aa316188599c16ce16bb063d835ec3f0e0dc7051382c5c10f61f0b057a82e64151e093d0b8a961bcd9de84b92ee7a759522428021060082434105a0a4d4a728790411de1ed932cc78ed6187aa3b5cff8af843876b16f5046b8373c3cbedad554da676d79b6a9ff16daa6b6d62d2eb794e6dac2005f36a1681058882b5d4b6a16c562da696d70b6ac5b5cf4a82e5b0b6b0c7926357e6d7a36a0c790b62b435498d6a9b5c6ea8235c12ee0b77069fb1953a36b81b5046b825dc1a7ed8550bd7606d7dd6a9ff1044b85add3d2a1f76f75af4355156af6b5044baf843ed6b08010fe4a3755956ad7550438831c414e20df7050782cdcf31e17e52ee7a3be3956b16b76b2a62ad62dae1f7770aa6cad62e9adcb4e95ac32641b6a0c970f478243c191e178f0687a2b53b96bcf35041ea12d5496ad735058785ebc2c9e16b705cb836bd42a9a4b58bcc8373d20a984b58b62a22d42f321e97045b85b3c1b9eb9450687622d7616a0a5f462a6c2d610021f0346eab99543f3208590b4b8265c3e6e0cb706678273d5e6b1e2f736a73cd62c5e093f2874bbb542f1dd735841ea9cd414becf30d39ac2005766a0a810b40a4153766b8dd55bcaa41542dea08d704bb82ddc1a7eff95536a74cd7186a174d0f8eb34d54a6a17990f4b822dc2d9e0dcf0497832bd3fe1cd3586ca8255c14ee0acf0f2f85b7c17be9ff0d29ae88d42c229e356c9a82ffd2c69d935c89a85bd43eae0d7704e78597c167e1e8f0f1eb0553226b9635045e87f5c1bee1e2f056f834fdac6a1f8ecf1ac2c44112e099706ab8235c106e09374ff8758d63c7afe54cb1ac7c0c1566b4b1711aa28d414a6165305d9858dc181e0c4f651ad52b43e658a35ca20ad1057e62cf315bcab6153c46b09ff5620688d62f5e164f0b5b82e5c2cde179706b7879bc1b5e083d7a2a630d68c1a8fd50fd785ebc2c9e1e4f05d785adc172e166f043785abc2f2e1eb70f37836bc8dd21e111e1782aec1b7616bb05dd835ec2ff6368b051ebf954163a171d053791da418dd8fd58600824445f760de10408858445b7622e7056b82efc16be16d706af85efc3eee16ef05e78790415760dbb0b5d82eec1af617fb1b45b77556962e154eeeac2c742e3a35fb06df99d04137d8dd5844185acc3c86094304b18358c16c6176306b982dcc186e0a370ffb8203c165e1edf0f9f85bfc3ffe0a4310a5a7fc515aa90550fdfbd4557c22093d0f088213bddab1e3d7b2a6bb563d2a093d068763b563d164102fb6ac9cdc68ce0c8767aa8c19bcdab168371ca69b57b5aafad5456ab1953f5ab1f1d4f4a87f7bb5abead5049e85a3bd5abf5150b1e834443fbd8ad5840087c6411320c99766a8235c12ee1e5f0580832042d1ef5150bd089383d9aba4d5466a829dde9a98cd5da6abd357f62a39f2da6ac225c166ef5150f08aa20349ab24db04388225c14ee0df70ffb8283c2d6e0b370f4a989bd1101f0d5854b9eba5ea29d0d58b7a8335c1aee095f5bb08326473e61e8f7d8a87ebc2c22f514d7aac3275e629cf55868987ae42d76164706a275d57ea2ac755047b820fd1ca9c7558688aed55e0aab654ddaafc154152ddb5586008220c2cb21e5906cb82adc3d9e0d2f74aa931ad20aa17cf0412bc1541a1e1e9505cc85be4190e16870f4385aec17761fbb06fd85dec13f685550f9e88b030aab1e9d0b4e820bc145e8d15274b7a5562f4291550f27ae514a09a0d0f0f0885f3b22ab905511737855611ee8e54d0aad6835eca9c1558fd7ad1545f75fe55eb2aad954b53a16937b2a8b6ec12228e558fdfa5953ecab174d231b6d9563f1ed854eb2ac79bde8a996558bdfb1953ccab174d0bd1918db8cab08010f81b6155e8aa0b01064082a0c2f5e16c5462a87f7c162a0ba355c285e8504aa1e110b476095615665a9d2a56822cc17e61fb3049d97f1c3e758c55c02a82acbe8ab94555a2ac5d34c9d24636ca2ad31ac2d8a086f7a82ae1242f42784b23747615618f2ff9567d2b815520aa25bb782ac5c54b3c6a8492cfb641562e9a4a6ef02ad61242e9a54f36ee060156a9e6b300ffcac7ad59f4a17a157cab3e557091af958488a52c39f2b0da30b4996a744b75b795840087c0c2f321f99042c8265c3e6e0cb705678273c3c5e0b2f0b41b8e542d8a164f061ebd4542f42b594f1cac30f5dd2a164f7a8a85e849ed2560d0b8abe50553c2b6e11d9d8b3ecda41b5958559833143d6a4f692a5682444ac1a61252d4e82f3c17e69195058190fec1276ba010645941b4cded))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010414aecb418820b11054885a4413220a69044b8265c1aae08d7041b824dc1a6ecf4d69d685e85575a1e11048882a5c2f2e0c9975d6c3455a819abad8b6b87c7515aa504d2b31b72d3a75ba3ad673a85d350759a3ad864c991bdd9a983adef56825242e2a093d66daa0085bb1a0d1d058e85c7417ae09d752d682e8d7d59a5ad8b59a37542f2e082506d8835ec16f616bb04dd82a9c3fce08a70486879b42f7a0c7d048185dcc12fa0b130b0e6fab651d6c40cef56e3754152e0b994e5682a8d9e5a0d1d058e85c7413620bd704eb835ec16f6177b0b5d826ec17760aa70b338229c3c4e2c31495687cf5855992ad8441a3754139a69b2e156c220d1baa082d04b6831350d519cadc6eaa82b42f2e08250f4a9be8c1af60b7b0bbd8da042d7609bb05dd82a9c2cce08a70b43827e56ec2088346ea83474163a171d05ebb5cb413ada0ad85d182c55ee5a1e9d04d885dec17761e273404908639e5bbe110fee945abee5b09d70b8e9340bae5bc72d05a18313411460a1ce396c220c1a1a1ec304b66ecb7541a1f030559a18b43d06098305298594c3ca60db305d9858dc181e160f05ffb58b41262e92d064c826d473e60c4f05e587f2c19161e8b0b45bd4542f42fe2d37b48784410fe1f1d041e96dd3d25bee2d067fa3d341afe171d3522bd4542f42fe2d04a4a7535989aca34ff16c313cded21e110bd1821fbdc5b0b1d35228a1dc10fe9e9505d1835bbac5b08c5056285b141b6a1eb5473a618b7939aca2d0b62836d59e9af30d7da682efb945bf3cd068e82c742e3a1f1d044ebdf35285aebcd4e16bb0b41bee8c2d0fc7670b62ceed7ccf616fd0b410e217374616c32650859f42dd3e6a10b4193287ccca16c7c5c3fae0dd75ba687b5b085bf5150bd0bc0b42fee0d3f0fc7bbf342e2ad40d0f377c0b7805a0b770b47830fc2c7e17154aa6700b79a9adfcd6a0685cdd0f99dfcdd7e68b6eddf9b09115de66bf3614de0c6f0f5badd33ef9b0cb70f17bf333af9b0adf046fadd342ebda7cd867ba3d342ded87cd85c7add341b1dbbcd8bdf826fd6e9a0dbef5e6c22f417ee177f5ba6859fbe79bd2b57986b97355b9a17d704fb824fc177e32e10bc7a7a5410b68ed50b376b7363f920ab34ae682e542f2a0a5f2c8a65736187acdb4f2e6c20043e068dd50fcc821642d2e1f37065b8333c2c5eaf34e4e6c25251d9a08710f8b832dc2cee0b7705fbb3d35bd9a1f1d5206823dbbd9b8ad57a8aa8ed43c22163d047b63b37ea2a17a1436682314158a16c506da87ad5a66986cd840087c0d1baaaccd0fcc821642d2e1f370667858bc3c5e16837e66b8e543e32089904daa0433f99b0b1d0b8e82274185e8f4d0fe76b337319a1757052f824fc1a7ef8cd058e85c74113a163f47a6830fbf19b8ad554da858f4820198cd8498a54343c2216116798a510568824a6f75f2821bd9a9a0ba357a683474163a171d06dfa5534137daf4dc56a9204b9e9b0db5407a63d3616da0a9d5ba6c7cb52a9a09b55da6858bc127e09ff66a67ed373d2a166edda6ead34199e0a5f04efb3533569b1f0346eab0d341b06175704bb832fd4daa0b150bd770d373a9acd4d633aafa54162a164ecea6fd454162a171537b473536162a17157a8aa41548312f0d4caa6f3435ea2a17a148c685d3412221e111e1782f8415761ebb06dd85aec13760bbb06bd8791c2ff60b871b45b7135dc9a178f064b85a3d5899ee4d8fe482acc127afa4d065e82af42fae09f70b17824fc13feed150b377e9361002958d462682a042c6e8c4d05cb82f141746a09905bc878e5d61a8dd50ffc858c4e09aea0d04a277136199e0c8f049eb6253589b0c3d462673136127a0c4ec626c20043e060ab370268260c14a616530607835bc189e1f3305d1820ec2c761e3b06458262c1716088b05558372cd809e04dfdc6a6e34121e7ae905d1a82642ef20b790f1ca3e343f8aeb0cc7c6e37543ff2170f0bac8930c111e0bc50b18830d41289fb8d840087a04bb9e4f6acdc6eb6342c9ed6552ee7a44850972586f3677a7595004208c90fa4bb635c81a94e50b57776362d1625f34abc7b636999e3a10d6c6c20043e06d58d0fcc82165dd29d58dd84ab10332b1b0a5f065f85ebc2d1e0ba3049eb903419deeb05119d8322c3e56083b0bbc9eff416b2699ac8c6f88d5bd1a0a5f065f87f7c3e3a163d462a77a37c91a0c792bb4858441bc2d9c1055d87aec1b76b4b15a20a5105da1acf317986b61542d7609bb05dd961bcbb9e80214890896ec1af60d070bfd87d246d160909464687f241bd20a3104d4a4c34d5d2bd0cc646c7f2410521e6904b4acc341351e48ddc46858dc10fe0d6f0bd193e2b711bb4414a20bb4359e62888d2537821bb111b0ba32826b1034131e0b9932b482aec3d760dbb0b5d826ec17760d7b0f2382e1c187a8dd5504c85de416f21e39720687fe42dde175912618267c6bf60c3523f47ac36785e0abb0b5d835ec8ed1f30d8f8eacad3661b0de910299c133261b082904b485d543cd216ef0518a50337a1b0bb5048187b548ff1ed0d85e787c758ce9cd0d8f8c822641932e50d0bc7a5437481ae234f286ee43414be09df0647a90359e61b90dc08687c0c15660a530b29858dc181e3aa105e58322c1076f5150b9982e8cded1810d8fe4bd4542f42860d0f08858452882b44104d482f2c19161f2b3036a2b543e3a0a0345e061837a56a090f064b82cdc2d1e646ef506c78d440a5aa0d8b7a87d5c1aee09cf0b2f82cfc2d7ebc0d064c836d43d1ea40d5b3a6f03701eab6755606a90343d1dac0d8b8abd4542f4209110fd7b50361746c40cca06c7f14ce81e40d8fe291da3481b1e117a8a710361002093d64bc9773d41321e8b046487d2416f21779059d85b042e42dd78c806c3004110617990b2c8796412b21e9706cb822dc156e16cf06e7834bd65ea1e4f7afab03d42e9a0ba3058ab8fd5a7ea0d0f05cc87cf54c52082f2c3982c74145e7c733ce574fd6b3c6171d4d7a78fd63f9217a131a5968941a1e171d049e961bcbb9e1f494ebc91f2c1351) (ReplayFast.packedGroup 5 0xa95054785a7c2c3e093d2ee7a4484b0dea3b5049885c743f92816d06ca8255c14ee0acf0f2f85b7c17bea449191782ed419e2538edb4ec2e8d9fda816d0547832542d2a169f0b0f87cf502da0d9504ab829dc159e1e5f0b6f82f7d4c521f5f738e82c7419be1e11061eb7635097280212c37820a42d668dd540b68365418aa0957053b82b3c3d9e1e5f04af85b7c17be17df0619bfb6411660b55041d830ec2c760c8b05458262cd0e616ab04358596c3cd60aab06bd82decde9616bb04dd823bc2cce0847446279c7702da0d9505678797c2dbe0bdf268176c7702da0acf0f2f82f7d52da96750ba6824c502da0d9504ab82d5c14ee0acf0f678797c12be16df05ef85f7d4c3a951d05d782445123afa74ca8ee05b41b2a0957053b82b3c3cbe16df05efab874151e1e11788ea24763fbaa3b4f88ee05b41b2a095705ab829dc3cee0acf0f678797c12be16df05ef82e8c9ae5ae1dc0b68365412ae0a7705678797c2dbe0bdf438a6987702da0d9504ab829dc159e1e5f0b6f82f7c1a3a0b1d0b8e8337c3ebee3ed05d7bf0742f421e1175d682a3bf83b9fed058ab3fb502da0a8f05cc87cf4121ad3e906008220d1baa816d05ab879dc3d9e095f0befb20749a220a4d0626bd0a3903b08290b59a05b414aa1e5505ab879dc3d9e095f0513994f42d76164736a567fb6178abbed068ab3fb6147a816d06ca8255c14ee0acf0f2f85b7c17be0ba36ec6afab377db816d05ab879dc3d9e095f054782e656ada16bb055d87cf5cce9e3edc6eaa05b416ae1e770f678257c17be17df063c820941222fa750feea07b41546c5ed054782e64dad9c5edc0b68365414ee0acf0f2f85b7c17be3a110b518796c1ab60a8b04c587fac3d360a9b06ceb712303db8dd540b68365412ae0a77056787b3c3cbe095f0b6f82f7c2fbe8d6d52768b0c43f46166704b385aec177617154890a12e4d9de9d652ee7a0084b0de0d7b0fc385fedf9da94e504777f3b6105216b346eaa05b42cd21e5505ab879dc3d9e095f0bef99664ffba26fad276c20a42d668dd540b6831543caa0b570f3b87b3c12be17df5db6823bc574e0b5120fb909743e0a0db1041889454189a244acfb6c3004105216b340b6829543caa0b570f3b87b3c12be0abb0b23879042d7247e8ddb6e05b41b2a0acf0f2f85b7c17be17152c37a448509726cef4eb29773d0042816d06ca8255c14ee0acf0f2f85b7c17be94e4c6b6e05b43e7a0a8edab6c20a42d661f1306fea05b418aa0a550639859cc1b8e0b170f8582bd352db816d06ca8255c14ee0acf0f678797c12be16df05efa8eb302db0c010441a41b42c8217990b2c87a5c1b2e08b7055b85b3c1b9e092f0697832bc155ecf4d480685c64193216b504da8e7cc1a1e0bcb0fe5820ac19161e8b04c587cac1b56166b0b45831ac12b609ab6c36a31b43c22c0f4c636d91bdf62a1e4f0412887cc1546232f0be7ae1b50aaa724adc36c7f751091d86d8f4a85a5474221e4f0ba7a2124de960a0330e28353b20db)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ecf04af85f7dd73a08c5056285b141b6a1eb5047782ebdecea0d1d058e85c743e3a0cdf0faf82d7c2c620b5106d8835ec16f6177b0b5d826ec177616674fb68211c2d0e2c3173c47ae7702da0d9504ab829dc159e1ecf0f2f8257c2dbe0bdf6d8e85f9416ea177551d6a05b41b2a0957053b82b3c3cbe16df05efa59d42e9ab69d05d787a54112a) (ReplayFast.packedGroup 0 0x40b68365412ae0a7705678797c2dbe0bdf75cea7fc4105216b346eaa05b418aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 175, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h100, h106, h113, h121, h124, h128, h145, h175, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1ffc0ffd03fe86ff02ff407fb0efe06fe817f413f803fb87bf03bf40dfa1afc0afd80bf073f419fa04fc08fde00fc1f7d07be81df06df60e5c065d0d2e8297009770e2e062e8117410b800bb0fce07ce81e743738173be039c1d9d06ce816702674033b0f4e074e81a743538053b872703274113a009c1f1d83c701c74363a0b1c031de1d1c0d1d028e8247004761e1c0e1d030e8287008770e0e060e810741038003b0ff607f681fb437d817dbf0ef605be837b40bd813da01ed87bb00df41dda06ec1aedc05d83afa1ced06760276c11d801da1f6d07b603b6f0db606be815f412f802fb0f3e073e819f434f814fb809f071f418fa0b6c036d875b035b40ada096c016df0f360736819b434d814db01360e36831b408d810db801b07eb41f5a07ac1bad82eb00eb43b5a0dac05ade047c09ad00d687ab03ab606ac1aad055680ab072b706560256822b401583e5b0796039686cb41658065bf874b034b40a5a092c012d0f16c1c580c5a087d003e0d16e0a2c022d0e16830b010b6082c002d0fe683f301f3786f302f34079a1dcc0dcd8173027343f7a01cc1ecdc1d980d9a1acd05660166c3998199a04cd04660066f87d303d34369a0b4c034d0ea6c1a980a9a094d00a60f26e0e4c064d0d268293009361c4c0c4d022683ef01ef78213001343f1a0f8c078d86e302e34071a1d8c0d8dc0b18131a018d0f460746c0d18351a0a8d01460e46fc1918091a088d00460f8683c36070c1b0d058680c30743706860286824343778021b0f0605de80ef41c180c1bc1418041a1c0d06060206c1018001a1ff507fa03fae1bf40bf501fa877d037d605f409f500fa83bd01bd7c35e815ea1cf5067a027ac11e801ea1f7503ba05bae03741d7506ba876f015d6097401750f3a836f039d7819d009d438ea0c740475821d016f43f6a0fb407b5c3768176a03b504de06dac0b68136a01b50f5a00deff075a035a86ad43d78156a02b5872d032d4096a08b40b35c06683a6a0d35029a049ac02683c6a0e35031a0d1af075e051a808d43868186b021a041a87f541fa80fab86f502f5407aa1dd40dd581750275403aa1ed40ed5f035e036a86b5415a805aa1abd82af00af439aa0cd41cbdc197809aa08d5006a0faac1ea80eaa1b5505aa01aaf0eaa06aa8155412a802ab0f2a072a8195434a814ab80950715418aa04540855801507e541f2a07941b95f82e500e543b2a0d94059504cac0328097a1e95074a034ae1a940a95014a87250325604940895004a87c503c5781c506c54162a03141d15834501454122a01141e15c1c280c2a0a15010a0e0ac1828082a0815000a0ff2f83f901f9437ca0be403e58779037940bca08bc00bdc13c803ca1ee507720372c35c815ca1f3d01720e72f067202728239401c83ecb07b203b286d9416c806cb87590159412ca01641e6583990199434ca0a640265fc38c818ca04650432003287e960fa407a50dd282e900e970ed206d28269403483d4b0752035286a941548054bc3948194a04a5079e0452c01483e4a0f2503920192e1d240d2502928249004961e240e250312828900897c1848084a082500120fe2c1f880f8a1bc501e20ee2e0dc405c504e2807107b160ec406c50d6282b100b17873103314098a08c400c587d101d14368a0b44073dc3678068a1d4506a202a2c1288028a1e4507220322fc3488148a024506220422801161f840f8503c286e102e1701c20ec2836140b08030b059e0f4283a143508150bc0908110a00850f820782c0e08360a0b0501820e82e0d040505048280cf004161e040e050302828100817c3808180a040504020002c3ff01ff207f90dfc05fce03f81df906fc817e027e601f81d3d0f7c81be06be782be00be41a7a1cf80cf9813e023e401f21f78053dc1278027a1e3d07bc0dbcc16f006f20d7902bc04bcff805e079e41cf206781a79053cc04f01c7a1c79063c031ee04780879003c87ee03ee607b81bb905dc80ee076e7836e016e4137201b81eb983ae01ae435720ab802b9c3970197204b9045c005cc3e701e7207390d9c059cf80ce074e41a7205380939009cc3c701c7206390d1c051ce02381c39061c810e020e600381fd907ec81f6068f786f602f6407b21dd80dd981760276403b21ed80ed9c0db035b20a3d011e056cc05b039b20cd9026c046cfc01b03eb20f590dac05ac80d661d581c3d06ac81560256700ac0f2c839640cb034b3052c012c8716418b008b3c10b000b21f9907cc03ccc173007321d99061e02cce09980199021e81a606a660a9802990e4c832601267c113001321f19041e078cc0e303632003d0e8c068ce05180919008c87860386606180a19060c810602067800607fa41fd207e81be982fa00fa43bd205e81fddc03d03dd20ee903740d74c15d005d21ce906740474fe00e81f6907b481da06da416d307ee01b4875a41ad012d3805a079a41cd206681a69829a009a438d20c680469e086800690fd481f703ea607a81ba905d480ea076a706d402d4826a403503d530754035486aa415500553e1ca80ca90254822a002a43e530794039486ca416500653874a034a40a5209280129878a038a40c521c280c29e082800290fe486f703f2607c81bc905e482f700f270ee406e481724139003930f64076481b2435901593f01640e64833240990119200c987d203d240e921b480b49c06903a920d4902a404a4c02903c920e4903240d24f0524012487124189008930424002487e241f100f1382e200e243b1205880989806207a241d1206881a89f05440144872241910091301ee044483c240e10361382c2074241a12050809098042078241c1206080a09e04080809000487fc03fc609f001f10eee87bc03bc703780d7882bc41bb839e306780278823c401e03ee3fc0bb836e20b7101b80eb8835c609dc057100ee805c079c707380338869c414e004e306380438801c43f601f63c0f6037621edd076e05d8c07600dba1db10d6e056ee09b001b10f5882ac00ac602dc1cb10658812c07377c116001621f31079803988337604dc08dd0d9880cc074c706980298824c402603c6307180318868c414600463c3860186200dd02180418c00603fa20fd103e80de8e0bd003d10ee883740174609d001d10f6883b401b47e1ad00ad1016887340334409a30fae0468803443ea01ea381d406d4416a203500f5d87540154412a201501e51e0e5006510d288294009461c500451002887e403e4703c80dc882e4407203b2306c802c88264403203d23e0e9006910d4882a400a461c900c9102488224002470f88078881c443620162301880e88834440a200223c3c201c22061105080108c0eb838220c1102080408e00101fe107f081f806f861b5c03e10ef0837801787f04f000f082d743dc01dc206e186b802b8405c21ce00ce1c09c011c200e107b003b0c36c016c203610eb006b0f02b004b0805843cc01cc303300d308298404c038c3831800d741f4207a01ba182e800e843aba1da005a1f00d0075081a84354015430e5006508357409401143802807c841e4207201b2182c800c843a420d200521e092001210f108388018860a2002210e108308010870410001087f041f800f830de005e080f043b801b83f02e004e0807043d801d8206c186b002b0405821cc00cc1c0980118200c10fa007a0c0e8036820b4101a00ea0f06a002a08250402803c83072003208690414800483871001574188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f00095de015c1e5d0d8082c000c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dc904424d0662e261792920cc30042d92174704638331c2f360a5b06ad8576c1476173b04ad89ba247d30c010b64821ec14f6167b0bcd8296c3cb60b9b069d82f6c127626e98f208232419920dc1146448ba6180217bd0fde85e6441521623068f8caa440d20bd914b482ff411b21e411c60831b42e3e356919044b5a6174a0c249ab4c7dac17660c4b17b84a5a6100217bd0681835f4165e176b0fb5826cc17660b730bc587dcc18961df904428d5c418a20a0106e8481a6100217bd0fde8c6a417fa0d0306be85dac13660b730bc5877e418a20a0106a08d3c263530c010fde8236418061e410bbc82e6c5553179b043d4caa618021747066385e6c1ab60a3b04ad833242f821e409054c2fe411c62f298fc58dca617661fea9394c30042f7a1fbd12f0896c45d922c2906ac82d6412b21e4105fe821bc17360d030bcd828ec19921e710b328c3224453174b04d98352a5853080106bc82f64113a25c90bb587dac13660bb3049587dcc18960b2f04428d5c47b930dd10b9082884161925c9990485ef27393174b14e4c26cc123531c9857c87cec3cb60b7a9764c30042d92174704638331c2f360a5b06ad8576c1476173b04ad8f38251931f7114704c32641c20d4b1fa4c26cc5e93176b06be4dd2618020c2105c08a3c46a9225b116a44f5262f060bfc96a4cc4444b113549860085b243f7a15db0eed82f6c2f36085b052d834ec1b761e3b0464833242fe209a10f84834243ce20d790bbc823bc13520c030478821bc3bb20ba5107085c4c1a9616251ac4c26cc2e9525898bde87ef42d621f3106c88a02474120d790bbc85e641806370904e7877e43f160bb30ff587d8c6a820d1f06be831b42d46171e9b84c256410de36090ff582ecc169617bd0fde835f449e20d030f3882ff4199217471704c5e6c147536098bde898266f221f629d04c5ef417b232098597888261afa3c098f5187d8c190a17eb04d98212a501308010bb587dac15d609b305d9829cc1a9617eb0fb98312c18e61f6306c08e3c42e3e0dd106368347c6a8209cf1d7882f6460213af18400835e412b2086f127882d0469e3089d1f68493c62cca20e09c78c2e8c165d28f1843d8f90441e3179b069d4fdc617b22f719ab882cba6ee308c913b8c342413513b719c0885ef256e316510f288273c1a3e0b851aa04d5c61b0a0ba306424e5c6180215db05ed8d2042f360a5b05cd85d1c3c760a7b1de882324199217790be0826843c8138718600826b42f5a22111c608787c2bb6179b0ba38ef4467633e2115e0879027b631f1d10088bac44b630d8505974e6c663a217bc94d8c788c1ac531b18bcd85d1c77a13eb18689835f25d6308011a98825041b021eb30639826cc14e60b730bc5824ac2fd60aeb179887d8c6ea23fe09798c2eb42f5a221106288787c6902179906ac877e4139d3531860087ef46aa215db05ed85e6c14b60b9b0ba3829ec3e0e1e4113e8826b41b5a17ad0b8f8787c17ea34811de887a342ef209031be8c7ce417f927d191e88ff8277a31fbd0b6182b0c17f923d18bde8fb445ea21f63040d87ecc53a30b2b18e8c2c3415ea0d7c9f68c20042ed60aeb04d9829cc2f16092b0f7585fac18e6170d047183604138217b505608fd463bf21e2297a8ced446ea317bd148882c3276a30d2b0b9582ecc10e61e1b0b8d8e1426aa322110fce8787c7722170d0495834ac1656172b04d982ecc3f6608730bb58786c1036171b1228c7d8c70a317bd06be8320c40a3179304c9859942fc53791859789e463d460d7c9dc8c20044e220d8104e085ed415820d1f1e4885b447d22171f10c8c31b463013e91847a87774161a092b04d987cac3d56178d0f164f2463e6216b105a8831b4139e171f0efc823d43f160b0d05d9834aa4e2317bd0f59831cc13660a73049585fac15d60b0d0fb18a44615060d7c9888c7f4464220b2f0b8f8d84610960ba304d98a8462fd61f629908c5b445fc1221184d6836b4175a171f18c08347a70231f630b51835f2602308850597480463e863fe18fce8787a5fc31fd1059785c7c77c30ba30b424af86165e0d85044248f862bb63de18bcd82e6a5bc317bd06a1835f24bc30c010b64821ec14f6167b0bcd8296c3cb60b9b069d82f6c12763e411e70c232419921e410fb88594451c309a904f487cc241c3179904ac8231410dd376185648214c14ba165d04de4cd8619e209a891b0c20042c221e11188085e1446422ba106c087acc2f660c7304d987ecc14e6170b064585fac14160aeb1d908fc842f5a0cc30fb185ef41afa1683063c829e418ca1e5895d0c20042f7a16110f088c40446420d810f5985ecc18e609b30fd9829cc1056092b0bf58282c15d63b210bd68330c3ec635411f90835f41506087518a04fc86159208530f298254c2e513b21856485b7c3c3e17289190c20042f7a1f35045a8207c173e340118a0826cc12553e2186008908419921e3b049d8296c3cb60bdb044387ac417820b8c9210c30041b821fc11810c7ac455820b8c9fe0c5b243d6216b106a885f4413512bc186008fb0411921e3b049d8296c3cb60bdb044385ac43d420d8c9f60c300415420da11360c5ac41b1a2ac185ed8cb0614b61f069160c30042bb60a3b0b5882a84119138c185cd8316c2f360a5b0aed828ec2e762741846483324568316c90f5885ac42cd209e904d44d506175a162304714e5062cda0a7505c64c5062f5a0cc306864f906180216c9053d859ec14b61e5b05ed824ec11920cc90550834243e62166904d44c1063e120b390464835e412761e5b0b3d4ee0619922b818fde828ec2c76179b042d85d1c2eb60bfd0bba8208263030c010b6485ac43d621fd104188ea063ca20d511940c7904450309a9062d8296c2e7534818fde8576c17b6179b052d85d1c14f61f7906bc8310c2d860bfc9580c200415920a9f05af85cfc4c013501860085b24152216910f984c40610020ac905278793c3e9e260186c085ca42f6632018fd98282a44030ac904e7828bc2e513401840082b243d66080b06c08597c2e51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb905dd85eec2f36085b051d87e6c19923e0d8b78879025c1b0c010fde82684174208c9051d824ec2f361e5b0ba38221c17fa2af504c283114148a0b2f04e78293c6bea0943040185a3412ca09ad195a4d7d672820d8d1cfac347c135a0a6d0b1185c7c6ae20ba304258f8d42ec52af59c2a8293c2f0a096504618fdd269eb16c904648332416121f7104d4483d6147608c89fbac30043f7a2fd504db8d4d42bb60bdb0bcd8296c17360d3b05dd8781c3c761f07103a826b4175a0d1f143a8310c3c8623b50f4687c742cea1e411d9a822e411dd28758fce8ded4180120758fde8ced418862bb49bdac23246aaa09a1055c4aed6656a0cb899dac7e74476b0c010b6487ef411920cc904d0879047c421fc10fb8829b4131a09a90f218aad62e120c0c995ac20042f7a0c2105978f0241afa176b0575826cc14e60c8b06398dcd614f230d5043c4ecd62e262b3585128e7242f2523358bde8d5047e9217ea9a9ac884457ca0a6d0b8f82cbc6c2235709f1ac26cc2fd52e358ba587d2c13660bb30bf587dac76e12235864485e7411912c35868f8d0d67aaa09ce921ac26cc3f66176b040d89822406b166d1feac2d443d612fd58400828642daa09cb05e5826cc3f661eb30b45829e44bab0a6105b08360253ab2ad5043c8322c2d1609b30fd985dac10363b70956ac200441aa3b710bb582bac13660a730645831cc66a930d58ba08360241ab08010bf58206c13661fb30f5985a2c66ab0d810ba0829e27aab162318a28d5026aab16c90464833241612336098aac95143f32086f0578833241042163b042d85d6a64ab1fbd043182ff4138617470bcd82b1a70ab2ca51d4a879e477a234810663888441ab6095b1cca896c46f4a0a8d11f28b694483209b69ccac23541aca08651bd2826dc11de0a8d059c89062752b25b1110a8599410de38950fbc880941aca09b69c4ac5e645e2a179b0aed8884451c92f158fde82e6c2e8e3d1505fe85ce410ca08ee9e8ac300411b21f590f20821bc16720ba50477484561366166a9f0ac26cc10e6176b060d8edc2742b16d506128c8566b1209ca910aca1942f32316504db8b59444222ee511f28d214139e20a90b118347c2cda2be59bd287e74718123e58bde8c444165e16b11e04829b41afa171f182287daa7dcb0bb306254bb96100217bd068185ce41afa0b2f047787dac17661f73062587d2c494928e58fde825643eb209cf10548588c1a3e29690b3682ff47e0a37a49eb2c356c12b52d658fce8e5c26acb1f590bac8e59617fa1f390f204c5962f7a0a1904ce85b5413960bcb04d987ecc1096176b058d85e4c1afa0c83064282cba50cb34810fbc88844404a2da504db4de96180216b10f5885a843c8223a58b2889514139d2da58bde82864133a16d504e582f2c2f9609b30fd9821cc2ed60b1b060d8ca961afa1793064187d8a594b25b1105282cba494b35710442830941a420dd09052cff141366178b16f087dac17661f73062587d2c6ae208850b8f85b4414da16b10aed8d2042f3617990ba38da624c4b177911128c092544b1e410528826a2444b0a191fa28272c684b09b30bb58b782704b1e410b2882012604b09b71012c7e7447313fc58bde8212c2ed60d7d05818220c190933c58bde8787c2f5a2b4504db828644b620b2f1d6282d0c1afa176b04d98272c7e893ac59fa28ab162f7a09cb0be5826cc10e6176b060d89e443ec528c58b3085d841b0120c5842a826a27e8b0d650b6a4bd16183616d5043985f2a768b179b0aed4ad163f123c590f8e8dc1417b21f431122495161b221e511d828adc2628b2f290bfc485162f7a3a4506be8312c17661f6a9d22c5ef4781235711fc2489164b620b2f1e0485ef41afa1f6b17c28c11617660c4b1fb84fe161afa2f85840085dac3ed609b305d9824ac3ee60c4b160c4b6162ffa0bfc9ac2c296c3eb525858b648576c3bb6179b042d834ec3ef609a90f8a82012750b17bd0ba585dac144a3c858589835f2590b17e30fc94d21618021fbd06ac82d64610b1e411042c2ff47e0b095b06ad8331a6e0b1f4312d889412760b0d1f0ff58588c17661f8b0bfc4b4162bb6179b0ba349416165e3b7904a08f7e4139e2ff904d982dcc2f1617eb1b2c87d8c6a822b7106bc82e8c1a3e0a7b0b8f8296c18da3ff985ed87ac25ff308010bde87acc2ed60d8106be878e478113df98b64859441ab20d79043d831ec14f6179b042d8296c1a76097b0fbd82f6c15f20a050f9882014144616d10f8a8238c135217eb0418826cc2e3e084b1df04ede610023e390bcc8cae4139e0b5904ac821bc40f23db11a6c82d043e823279153c826cc1a9624f0953ccbd242f7932798bde8f0243d460d830fb18783410361fb305954c1e61366176a903cc2004180217bd0fde8308414021e4104ad8356c198e0bfd0681859941afa176b04d985bcc1a960b7110704dae63f260cc5068d82ecc169532b98400830042f7a1fbd10548588c42721df91c9c8308414021e4118d48314412b60b7306ad826cc198e176b05fe894e61a060d7c9c9cc20047b620d411a6c484e65db217bc9f1cc2004180217bd06bc821ec18f60a7b0bcd8216c14b60b9b066d834ec2d76097b0ba38309c3ef60bdb0fc38790415f20c2118888f6c43e6216b106c888364139e34d90ba0877e45db3178b0fc5826cc1766176b0ff5835f43ec616831e044d36610020d8105708a3663d6609b30b39483662d921fbd06298218c1a7a095105a8826a43cda0d090bd082034165a0bfd0bf4829543daa09d30691830126cb3179906ac8273c54b31df905fc8588c18a13c598bde89c6412860b4306be85dac3ed609b305d985e2c3ee60c4b0fa58f6646733177911ccca3c447d13d9985ec8a66418423f7106e88af82533323e9120c87de42f320b2f1b4cc20043f7a0d851ab882214190a0dd106318348417f209cf05ac8256417fa086f0b9c8b5a411dd271984008dd244e5209cf05c288ba447d20d7905ec85a744b92176b0fb5826cc1766092b0bf587dcc18961f63059782e8c5833) (ReplayFast.packedGroup 6 0x16849429c214c3fb20a610f3b8f64c10f20c8b04d98202c1096089b13b14f64e180217990fcc85dbc11e22a930bcd82e6c3c82167504e6820846b0a0d869549c28ec3f3a0cc89149c30042d9208b10f28885f43c820b6905cd87e6c2f36085b051d85e1c2d5a1de91e89829844cc53d1384008214c1b022b010f5985ecc122a09b30fd98272c153639e29309c2004159216c90429830843fa20bf506c082ab43d6617b305c3826cc3f66179b04e58282c153615db04588354413520b690b948245473c716d514f1c2e5416a531e384008300410a6326306c0830843fb239c3053c8322c3d1609b304398202c1096089b0bf98ad8c3c821e51045889d8e56463b6386d182d4a56c716c905cd87e6c2f36085b051d87a1c2f0e2a630b56822c442fa1de913918998e3cee3a638fce8232254c717311f514c98e4f4617bc9131c7e843c2209110f3b8333c14321e6506d7820042f7a25a306c089e8e3d660c7304d9829cc19160aeb053c8d68e10720d7c92d1c7f6414f21e8b043985fcc4e453ea3863a827325d47080119618c48c3f421e110488879dc199e0a190f328c60c2ed60aeb04d9829cc2be60c7306c089c8e14120a9d05244ac8e159216c90b68820c43d0a09a906ca836a42e5129239a1185b22624716c91c1187f4417ea0aad05c385e1c2f36085b0aed82cec63023423848c82c6413513823860085b2473863181048c82c6442fa09a9069d85cec2f360a5b0f438316c139a16750f204e70e180215db0eed85e6c10b60b9b04c387904758716750f288273265870a451161c230c199d3cc386008e3047c421e409261c78143faa0a049461c35643ef130c38f3085bd416193f4384d9836bc2fd627438fb18ed0e2f7a08530f518368c7a870d7d16a1c2d4c11d625438fd982a6a72870ac9040c830642e51214384058282c3c1609b30fd9829cc2fd608eb0f4d8f10e2f7a08530fb18910e1afa0aa305a94a10e2c2a1f990b6a8272c179609b30fd985dac2d163183043c48e0e6506081a9ec1c26cc13952d83983c8272a6b0709b30f9587aac2f1a092c98c1c5ef42e860d7c9f41c84542ed52e838b358f8541ad526838b8a835a27507096b0bc98ca0e3f660b1a9141c35b415d93c83860d8b20e10e60d6a9a41c2c6c49071fb304b54e20e2fba17289441c21e43c4216789041c3114148a1ed89781c7c542c093703852287de24e0709b3042587a1256070b8d0bcd82c1a46070c010b6485dbc5c9a17ee9281c2b2410a609e50af28779417ca176704738355c2eae1df70bfb8207c183e0a9f0b4f87a7c17920c2914268b77412863a3d052785e144cfa096519fec30043f7a35fd1fbe823226bfb0c010bf88c3f4199216f10f208316c14b6173b1aaa823bc165e17d915268309279fb1eb30639826cc14e617eb05758edc261fb0c010fde8fdf61476163b0bcd8216c173617470bad8790417fa23a506018200c5cfa082094bec5ff410060bcc90bec3004750216c8973ec300417363e0c933ec308412ca387d06d685c7c3fa20bf5105e8aaf4165d387d988882004597a0c4505978273c557a08c9105e878ec17ea0c8d052d85c7c17b60ba3045887d8c1b2217eb109c877e4136608591d5ec7acc1b012abd8bf887c2411de17d913ce4b2f6667a0a6d064685c7c5c6a273d105ec23242f420a3b0bcd8336a4e7b17f10f848c6b411dd333d860087ef4458216b10bcd82f6c2e8e0a5b05fe878ec3e0e08030464836842d193a3d8b648291472e238711de885d1c118e24190bcd8296c147622c10b9d896c41192166d1888834241a3e1f31152e826a25bbb3b1d06108c774149e0a4519cc4c7762d921fbd0bc28a17411de1f090464828ec3c76093b0bcd8296c3cb60cdb069d85aec17f60b470ba382f6c110e0bfd1ca08347c175a08c3188885e8417ea17f5112e826a454ba1f31062282cbc139e23351d2ec20e478112a5d86c8825446869225d8629834f410aa17e90f52832cc3c79285d8bd289674119217f104618f2744f3b0801061285d2c3e9609b305d98322c1b66373492cec7ef41476093b0bcd8796c2e8e088705fe8e5041a3e0bad0461879d459393c9d8bec82cba593b17bd05c6829b42e3e3c1d0b8983274144a1793051c8fd2412353b1d860087ef4755a2399120c85de417fa0a4f0bc28259458da1e4104a08f8841aea09ad0b36829b41a3e301d0b8f4f0762f7a1f4b171a82ecc2e861f6b06be4c07611862e3511d2895b411de376d051d858ec3c76093b0bcd8216c14b61e5b0f6d833ec17f61e070bad82f6c110e1f3104c683034191238ed04e78588c4152179918aa4e3b615b208210578828c4128a085504524ddb669ea2235069d82cec2f36085b05838241c181a098c92b6c200474da0c251d42826cc2ce60c8b053c858842dc13a6d840085ef414720c3916e64f1b614e60c729636c2e6c3f360c5b1c6085e6c10b60a5b04d6829b42bb60a3b04ed85cec2e3e08c9066485fc4435a08ef04618b8d4635b17130b12486b62d920b0904d4859a414621f309d56c2614188a0a4505978273c149e29cd041c87f64585a0801060085ef47f8a0db906be826cc3ed60aeb0bc582ecc14e61df905fc8312c18e60d910b118318c1b020d1f0b42825042cda16d10f2088f8411612c2d860087ef4479a09410f2082e6c12b6179b06ad82c1c198e0bfd1ca088cd41a3d23cd840085ef45b9b0d810639829cc15d60d7c94e6c30043f7a38cd051d824ec2f361e5b05cd85d1c110e1e4105fe835d4728239f505c64e336180216c90464833242fe2254d15268309411de0b090678826a42e760a5b062d8f8324a9b0c010b6485e9418ca08ef04378b936161208f105788ca02749b20f104d44a9362f7a1f4b046582ecc3f661f6b052589e441909284d860085b243f7a0bd917068fc3455ea098506228291419720b2f04e782eec2f761fbb0bcd8216c1ab60a3b058387e6c16761f4706838232419921e4105fe835d43ee235f505c6826a414da2ab49f86c250c661a3855052785e1412ca3f749986c3004148a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2de104ce85dac422a0bbc9323ca30c3c813a478f208236417f9324784888275a448f29230f984f11e122216110fdb4d11e10a6166b1c23c26cc710d284785648214c11ba249a9fc3c5ca4570e0a0a9bc3c7ed41699278784ef859b4510d2b878fd9823ac5bc1238784d98921a7b0f17030f994b61e3bba09bc9ac3c7cac3d56176b0bc68fa1a630f0c6106c04861e176609aa9f43cda1c2f792e878b84823226d0f092d0f81835f2750f08f30f184aa1e10a632878fb188a1e13460b529e43c2b24177a34878fd485922490f08531c43c226c16a528879cd58fc6c1b222d7b06d2828d42c6a09d51efd879dc143234070f288c48c7d3639c30b58824fc2da20daf05d1831d4500e168d05c687dd412861f631ac185faa680f0c0105c08ffec500f1f1d18918c66c127d3ffb86a88fa6c68760c010f508af6c768a16b091fdc2a7443353dfb860082b943eca0ce5066785fbc2ede08c31ebd831d43f3a2b7b0bcd82e6c51f60b811a7d8fa6c2d1934fb860087a841aa22bda947dc30043c8208d10f17836bc2c2a1695156285b5256f70863058382b1c5dd53d7b90a18e50a5af72f5b0f3b8c9ec72f7394304058282c3c1609b30fd9829cc2fd608eb0f4d8f5aa64f71f9d15ad830042d9217190f2883544487635bb1c60879044582179b069d826a47f820d0905ed8232414b61e3a9addc5754148a17310667836bc6d760943175dc31d4171936bb93a185fac3fd6081b060d826cc17661fb304398592c2e961f8b0b4585f2c5876179b051d83324119217f1149d87e642c2a0c65043c877e41a0a16d4949dc59144c7623030b4a85f642f4a0c24931dc30843e1217ef0b4a85f642f4a279c961dcaf6c68770c750b46490ee180216c905838221c2f361e5b05cd834ec127637710f204af6e180216c9069e82e6c1a7616bb05a38790413520da10bfa82fd43c7a17e89b6dc7acc2f660c7304d987ecc14e617eb054d82bac788524db8bee82f74493528db85c683324110e3f5b8f2d824ea5eb70a19182d8ed6a4eb7271b06de4ed6e66b62b5b85a8878ba66b7245b16ad8d66c199d2d5b8bde8214c3cca382b04d98322c139617eb0b3c829e411c61f630b41857e41afa16d5047582ccc6dd5245b9acd88b0a70b70b07142dcf7843c81305b9acd8333c41361eb30bd9831cc13661fb3053985fac15360aeb17654d66e148a3123049f8267463372f6b10cdc77741b793e9b860082c1c3e0e179b052d82e6c1a760bdb1fe0879025937083d0fee8926e2e520b530f05829cc3d35209b92ea820027e372ceb10f58a46a6e3717dd06de49c6e1592085304058226c455617289e8dc200410c2096106c04946e4ee21e409c8dc83c45245291b863a827343d0e09870bcd8216c17360d3b0eed858ec2e0e3beb0f3b8a48c3d62080105228333c11860b610530836047e861eb29df5c5b243f3a168d1af58f7ae3c320d1904d44d7ae180208c90664836847c1931eb859985b5243d70a350b1a8abaa5dd709c305c64dbae3f660a9b05a94ebae1a660b529575c7ac43bb6085b04c38fa8a59d7366b1f514d3ae10b6163a9275c5e4c71d7163305a94a3ae2cd609b30bb58c60c53552f6b8b35835ac136608730bb58226c18363d6b96f08f10a5ad70a7b0bbc4d5ae57823cc292b5c59ac1ad609b3043985dac11360c1b1e214d9ae3d0e09870bcd8216c1a761ddb149187ac4188a0a4506d7878bc7f560cce9035c23c419913fab846189d0c2fd609b304b28e0aa57570a490fb4836f247570c010fbc85de42eb20b390f204e6ae3f423caa94d5c5ef412d60d6b0fd9821cc6d57168b060d8eaae14f21f630b41835f245570c3d05a94f2ae18020ac904298784412220be10608879dc199e1e41050c879941736179b04dd85dec3d0e36cb0f178fa8c42fa0b6912158c60c2ed608eb04d987ecc13960a0b054d85ca4122a16d514f1836ba48573f431c15c20042f7a1eb30bb58226c7886081b0fd985a2c2cf20a79042c836045b97163906be4d72e2cd60d6b04d9821cc2ed6089b060d8bb2e63063c429b65c2d44188a0a050b0282c542bb122cb860085b24135a0dad05d685eb4127e083f04ef8d0cc52462e4b0f1782d44188a312305f08304473861e41055882e6c1062179b04d485dec5e052e4b860085be44e161fa10f088244417c20c110f3b8333c3c820a190f3282e6c3f36179b042d87a1c2f0e3e8b0f318ba8c630608590bb5823ac13661fb30bc58282c5d663ea29f45c5b2444c608590b3c85a2c3f66096b1c45820c4166209a90b6e83732711716ad055685774111a16cd054e87d743d79270b8bde8c48c146a0a4506d78333c64160cd51ca18202c141609b30fd98322c11d631831ee9821646b4608789905c3004159216c91e598e70c12ca2ef314698250410b21e4105cd87e6c2f36085b051d87a1c2f0e2a63045885ab442fa0b690ef48e98c526521f38b94825c42c912ef3860082b242d920a630f318ba8c6306087f0fdf8250410b2176b0fb5823ac3ffe1e4104d982ecc3f6617ff05cd85e2c13960c4b0505822ac17fe179b0fc6877fc137617bf0aff8276413fe0bbf0f7f85bfc15fe0cff047f87dfc2efe0b7f06bf825fc3cfe167f1759822c42da208311591826a417720da904df85ca418fe0d95053f85b542d0a1ef906df4bace15920d9110be87fe416d209150b9448ace5c120cc89e59c5b243fa20bf5055682e1c2f3615db051d82c1c11620d5104d482da412ca2d3304a18f4ce18ea1e8c9699c2b244c26085916198a4ce3cee0b610b3c8322c3d1609b304398202c2fe6172904b882a742c912c3386848e98a68670c01069d82cec2e76179b042d8296c3d0e1787062d8eb0c57a71e410fe882fd415593dd3840085ef410320c1906aa8335472862b0104058302c14161fd904d982ecc3f660c8b0625823ac14f20a2113c887a1251a708010b648214c12ca31e313098e70c452616d10b98820c413520da914298360456021eb306d985ecc1b2a09b305d987ecc139617eb062582a6c2daa0b5306d182d8c13f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105648214c725e0b290f728779417ca176704738355c2eae17f7060f8227c136e332f04718b8d479fa17eb0ff58206c13660bb30fd985dac169616ab0b4582cac16362c6f057287d9419ca0a4f0477821bc7f5e2a6f92b6831642cf20b4104624b1be48de1f9d1037491be3c3e3faf052785844655d206f94578a6ba7f5f08010bde8a95c475e0d810f308b72c14f123af840087d842f6a0cc10b86832f4119929af8bde8babc141a3eaf929c8940a5d5f1e1f0b4e85e4c455e0a4f1957c2914678922af8bde835f43d06098305868798453a928af840087e843c221e1f0b4e82c342e1a0cf51597c5ed41b01332f96f085dac136617eb1c7885d8a4a5f179b18274e4be193a312e9497c58343f69312f9d1782b2410a60a5d0b2e8e8dc2d793a2f99478c0bc645f0ac90b948202c3c1609b3053985fac3d363b469817c20043c0225cf059e8c43c5bc208e31eab85fac134609b304cd8d73e3c261f3292e7cf33c3e862de10bb58bf5c746e09b30b5e820ac2fd6176304168a51a459f3e970bde4f33e5d0624ce9667c7f842bc21e409267c77742d7938cf924182fca519f1ee10b244c33e10221de10f204fd3e2c120c4897a7c35c41189374f86008304417c21e4095a7c7e94729d334f842987aac11360b5304d187f741a59394f840082b242f7a0c990b4c877dc2e1e17290f4a87fc41849324f84b883602449f0d3b04d44f13e3d2a1ff10b124d13e10b61e5b0bfd85bec7f1d304f867d82fec7f1f094506524be3e18020a110bf087902771f0ac904ce835941726091b058d826cc3f66080b04b5836f4177a083d046e85ca26d1f0ac904298bbdc14ba228e9947cc43c7e1d228f98478f03c1ad60873060d8e23e2ec60ba305d74c23e541e380f1e074fc3e10020ac9064087c4419222de11a074cc3e17360c5b0bcd8296c1476173b111a8a43e7bd616c89887c214c2ed608eb04d987ecc2fd60a9b15a34a83e3bee081f1d1b8f03e3bba0c9d06de4d03e7bee08e29207c2e441a61380f9bbb8214a501f1ddd044e823d463ee081d1bfbc59ac4fef09b30bd54efde10b20c59068a4cfde174a16150b6a4f7de2fd63d5704d98268c3fba1eab06964c7de113a219a90fbc26a410b60b3a977bcd3dc2d3a1f4305de8f20c11c532f78b0882b3a45ef0c390fec87e5259ef2e83186b4d3de10a627770f5382a5c3bee170f0f478c35c6eef24370b3549dde6bae3bb711bb4adde15ca337784618793a46ef17bd0429899dc15c616e318bb4e5de4f6e0cc894bbc7e647f2d317796c3825ac3f660b1b064e82e4a4cef2637040f8597c43ae0aab0b55826cc17661e6b1b4b826f250ef34eb04fd4c1de14b60bda903bc225c1a220d9697dbc321c1ab61e7a93dbca16c14753bb78400892dc2c021e010680898dc2f7a08530b7187b8c3ca609530f4982ef46e4e166b0f3585d8c13660bb30bd585aac5c6e22d6925bc5ef410a63fd705d9830ac2d5634d710eb898dc2dc61ee30f298254c3c6e1fb506a68fd1c136617ab0f498dc9c2ec62e37841687f341039263796c38e8de2f7a166b06b5826cc10e6176b060d8f75a486f09b306b58226c10e60c1b15a34ff5e3cd62d8697ebc5ef4155616ab04d982ecc2ed61feb1eebc35f42d4617629aebc238c1836087306b58b61a63af1e371f904875e100217bd0f9a832d41a9926d785648214c13ca15e50b6a48b5e10020d4d056087d3269af0801056485c4419221f4c986bc3274572d20d7863d8216c13f52f5784298202c3c1609b3053985fac3d3632869eabc214c62ae0b531db88f8d41135295784d98266a62af08530bb5823ac13661fb30bf582a6c650d2a578400859e410f21e21162bc7d841b01345786788332248af0c010b64821c418e21f49064b4fe5e2c2a0bf897cbc2a741b79379785598274a4f2f09110b074ee5e11860b4e95cbc36f43fba23c691cbc9a5c40693d97860087ef472820b8d06c682ff42cea1ff50f204fa5e16860d7c974bc216c130d36978fee8921a4d2f0bdb118b8eb1c14b61f3916b54f25e3f7a0d3b0b9d8be9c2f360a5b043d8231c3ef2177905ac8df424e2f1fbd05918300c1409331785a88891a462f1fbd0aed82f6c2f360a5b0ba3829ec5fce0bfc908bc2b7418653e178fae857741379361786de87f74594d3a1795438226c3d3609b30539859ac3c16394310cd4e05e69060dbc940bca19c54ce3ce7064e8b79a5fcf0b590fbc4df9e3fd60c1b05d9821cc18d60d6b066e826f25bcf26e706de87f7475ce2ca712438b78413661eeb1cb38a6c24dcf39671db34eb9e5a8608529573c35a42c7622e7842d82aea79cf0ad51ca18d39e10160a0b0f05826cc3f660a730bf5823ac3d362de115434ed9e2cd60d6b04d9821cc18360caf06c28d61c3ec5396785d1832ba52cf0da305ca85a1242cf26670b644f99e2d920b5104a88999e3fbe0b1f04d44a99e3c7e1f1f05ef82b7c58cf2923101a4d19e2cda1eb09233c2b2449b608529433c337c3dbe091f1fd3ca48c43212fa78600834ec2e76179b052d821ec18b626469ed3c287c3cbe0c5f10c887e7a734f0bbd06de82f74454d21a7840c830641432340104d9859cc12560ae1048648a9e508e08191b8d4b29e10a638470bf54929e72860dbc9c53c5e8c16a60beb1053c2ecc19353f2786a0821425e4f1e4504624dc9e2fd60c1b04d9821cc10160d6b1ca182ef25a4f3f490b354d49e2d920c53053687ac4106a0805060a82be25c4f0ad51ca18af1c3ec53a2786de82ef4644f0bdd14234889e135a0bad065885ac416a20b1f14914a09e136615f29813c2b2410a609e50ef282f9417922ca51d4a4af1e7c6a080a99e3c84541b7923c79a23836f4177a083d14234971e2f7a3943050587ecc11d60d7c9f63c254413512ec78624859242c420d809d63c30042bb60bdb0bcd8296c17360a7b13234931e3f7a348505fe87de4555217469fa3c59ac2fd609bd041685d8a768f085315a3c8a1c2ec5334784298262c1096089b047c82d4c1b460c8494a3c7ed41a993147848885e7a428f) (ReplayFast.packedGroup 6 0x49e18fde8218c2d1a0b8d042187ff413855ee186298309c1a4e3796bb70c83c4521d56e18f0899b863f7a0863062285c6416a2166d101a8576c3bb60bdb0bcd8216c14b60b9b069d87dec3c761f070f638efac2d1a0b8d0bea8210cab8209c2a070c57d4fec3086d0b4657d863f7a0c530be187f0c10460c230bbe82bf44f0d5b6185648306c6fce08730be5835accac216d4beb0c2b2417960a6b04b585b547b7e09bcb2b0c31a413794561860085b2417360d3b0b5d879047e7e09a8b0b0c59bc3de20cc8bf30c28ec3c76179b052d834ec17b61f310b688a05af4c317bd064585fac14f216830fb1549863e2a09a8b130c7ef43fd20c4505a8878442cda20350aed8776c17b6179b042d8296c17360d3b0ba387dec3c761f0705c685a34417e08430bea9570417f947a185648214cc7420a5d0b2e91e042d7953a1842185a32c743080122e09a28415ae0c0f040f8340411020b9f33c087fa410320c190b0c8d00413660c4505a8878442cda20350b398322c2fd615db0eed82f6c2dc208e30bcd8216c14b61679051182e6c1a761f7b0f1d87c1c2f3220bf0bea82412f1430bb304f58788ad143085335109ac8418322e271ca18202c3c1609b30539821ac2cd61e9b2390c337416a60d330b5e5ac86c7026d20a590c31142e320b510b36880d4fa430bcd174b8776ada430ac9042985dac11360b533310933041b7a1e6b06b582dac176608730539831ac18361fcb066e87d8c18d231eab310c5ef46e4e1f630551835f2d4430ac90429827942bca17570bfb82a7c17921e1f063a940842daa0dcb0fe582ecc14e60c6b05b59c08619ba0bbca810c7ef43fd20c4505a8878442cda20350aed8776c17b6179b042d8296c17360d3b0fbd878ec3e0e3beb05c685a342faa0843192a9570616460c03048251706c1826381040087acc2ed652c13d608206c3f66168b05958a95c14f276c18b8682c34194209c106c05eb0611c61f63316087ecc2bd61e22a960cbf7c100162c18bde85a2c14560b2b2a205b30611364cc185648214c16a6271b069985ccc18d22f450fb152306c70270c186de97604490d60c1840085ef43e6a08b50f06834ac16560bb30fd9827ac103620deada0c20042f7a1f1d0fce8230ce2821f35045a8207c2cbe0b9f0f06824ac165609b30fd98202c12d6394322c05c506159208532b20829742cba16df0b5e9390651d61f613cc05590610027781040c83064d082438104d987acc2ed66c411861836043ec239b0b620c2cac76a21fb3175f551061afa168305418af7c10ea1e0cb420c214c3c3e3b2117138202c3c1609b305398246c3d3624eabbc0d6e043c3e6781a2c091e063cd624df06b556e06cb0253810fb08a3ac8b015381bcc091602c70309b321c0c7bac2fd620deaec0c214c1a661e330fb188e0c2f256581966f89b5a8b03718106de5e6061002166b1475826ccb901718185ee9d202a3030c010fde8576c3bb6179b042d82e6c12f617470fbd8790415f20bfd046882b64164624c2a940c7ef418a615e30ef187bb2b9031e611d5e5b20619ba09b304355d206594e24870471826cc3dd61e22ac40cf5943c816881863682d441561708191c3824aaa10309b30f598f46a8103086d05c65fc06100217bd042996c0411321e8f0b3c82d4c5b7e0c8aad80c5ef410a67501053c8322c3d1609b304398226c2e362b7f05a95d40610020ac90bde8214c2d061f053200859e419160a8b04d982ecc10161f0b04c587cac3d561deb044d87e2c13d617a305a99b0047e421e950574823a41a720ca1127f5b006159208dd0434896fc3c456401840082b242f7a08531fbf82b8c2dc621ff1cff897fc2e5208dd116f826cc3d660d81042c8788c13d60bb3068d8364a4bff20ff04054e7fe3d2a0d39107f87c2a43ff0801056483284164228ff057488b7c13661f2b0f55877ac2f4624ff8f16859342f1928ff917b85b2c41ff09b3116f4fdfe2f7a3d4304294ddfe3f6608ea93bfc2924719e0dbc95bfc2b8c2dc60d9291bfc59b43c222d7f866487ac44aff30770f1d4e5fe10020ac906d882ec410920896973fc3004718216b10aed82f6c2f360a5b069d878ec68ff08c91a7a87c243c81287f8f0887b5a60ff08010bde85fac103609b30fd985dac2d160d7d044c859e27b7f0c69066e4b6fe1366089a9adfc7844173d25bf8b3c877e42d160cf90fd985c145d7f081b0fb14dafe3d2a1624935fc30042d920cc9046485bc419e2170904448ca02497f0cc9046485bc419e2251a905fc31d477d53f3f8684830c42fd1373f8400858743c4a0ca104fa4ccfe2d9215db05ed85e6c14b60d3b0f1d881ac1351313f8fb1830b416193e3f8f3887bc4158a1f6e931fc20041a62240f0498825341b021ed10bd185d8a487f1fd906c04e0fe2f4616d50fec8cb7a407f163d0bf44ff7e13661eb297efc798458ad37df95af85c324fbf08010ba08596257bf0801053c85d0410f13ddf8400836043cb22d5e92efc33941b261f6f048d82c6c13661fb3040582f2c7e422adf8f0a85b5265bf3bf706c048b7e12360d929e6fca314790d2cdf86e585f2c49bf0bb30439827ac183620df8f118238a7ebf099d1c0b82e4a6ebf092b0b358783456bf1e4d05de4cd7e3e420d8091afc5a243c813d5f8bd0879025abf288304004d57e6d1e1fe9040c830641432161906aa87d5419aa259f047185fac1366080b1a2f8345c63ad345f84008817c19020a810f0b8f7ba40bf279f054b877dc2e1e394293cfc20045b3e08d7040f834041102340096cfcefbc153e3dee92cfc867c3bee081f0b4f8ccba433f08010bde8e47c13020899054c87a9c152e170f0f47824047286080b04d982dcc2f16082b0555859ac2fd60bf90bb182144134628470fa682334105a292f0b5e4e47e1002241f05738235c2cbe175f068082204680209b3055585fac43ae176304d18a11a483f301f0f0b8345c7bdd301f9df7878dc7e42080b04d985fac711d3bef9ef7828dc2e7e322e91f7c26cc10153def94f782c5c126e1e9f065f8c8ba53df)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d830b6a5d32610a6166b04b5835ac13661fb3043985dac16360c1b16f085e4c2c661f62afa4c59b45d756f4985838321c2f360d5b05cd85d1c3cf64d48ada4c7b84790d6b4984d987ecc12d670c0a9a4c59b418ea0b5105c68c08472360b06a6a4c30043f7a0a451b81915262ef21739059c8e91ad293089b054d826cc3f660d4b0f258bc9afc93085305a98226c153609b30fd9823ac63067a611fbf569263cb61dfab524c248c422d4a498b64834ec2d7617e904d45092610a63aeb06de5712618d231eb124353126649e1648ba24c225c3cca397eb224c2004149216490690948c2d09317dd17cb521263c2270499e23822daa0931fad049858126159208bd1a435fe264c7e0cdcafc4c7d0c141d6f898b2495e2414917789866e87af2af1308011391820241b0209711d905ae2610a622cf04759c2243f660a9b3ab85f6262c2209b6aec4c597c2dbe37611f4188b3aab1332f704bb5962616ee16110b9b5e626619e0c00acc4c21cc3d15698985248f21c3ed21728a8c4c5c4c2c1241898bc9829243e360a730ff953a26153a16093b1855a26599e0c00b344c30042d9208c9066482bc411e2251ab944c30042d921fbd0b5a87ad413ce16d70bcf8217c129e098d0522859b460420b0706a88e932e113176b0475826cc3f66166b05058929ade1317bd05818f61aee13081d050e8228413e94709afb0820faf6130801056485ef4e1e20d4324048206418320a190b0c87d54c412172904058302c141609b305d987ecc16e6178b04f987eac11d65a0906be822d4156a0881123383074bf621713048456826100217bd044c82a6412022a58b104c2004159208530b4087a0417621fb116f087dac17661fab39789cec41439480984299e7c49ae150098b9a87b9c15ae0c0f050f8797c3ebe0b9f0f278317c3f3e0ae50fce831d4b8620b070b8385e6c10b60d3b04238791c521e0d6d0576997c62de20cf1121d5e7c610a6166b04d985eacfde2757104299cec4bf617ef1bd7894ec419ed6ef18bf182e4a9de3178b0fc5826cc17661e6b32585ebc610a62f6b26b85abc6103a4af18f098921ae5e37571042954bc6122a17910efc50bc610020ac90bde85a043d020db105d8835f4189278f1941385daab1e3091105cf5a3c6788e1e1106a75c3c610a65b712bd882d4c17ba1e1306de879ac12d60bb30fd98786c16362050adb8c2004159208530b4087a0417621fb117b59c9c419aa4d7186de9d5c617ba0b52aab8c5b2416920b092f3885e6c17360d3b11d5826a418f617151173835a2bce316c9065d821ec4d06228111d5599c61476093b0bcd8796c1736167b11d55c9c610a60b533138c2f743c2617932e38c2874d8e327f7048d531c62f7a089b064d82a6c13660bb30fd985fac3f5608eb0fb1835f480e30c83054185872bf6308010bde822d4156a081cabd8c214c19aa3943040596ec61366091b0bc99cec63c260b52a9d8c214c2cd609b3044d8266c16a60bdd0f098368c172a1f32a2d8cf25c4d2e292318c05a6c63f3a08b6a4d8c7e742d4d71b1a758946c62fd60c1b1b93826cc10e608dd311853ac610a61f63281882a8c8d630b53044d96ac6153609b30fd98586c123608eb1c2850ac61b0278b10b94572c62fd60c1b04d9821cc1ad664b186de82f74490d78b18400878242dd217210f0e5c2c696620dbd0b35825ac1ad609b30fd9821cc2ed60b2b060d8dd443ec57b31b518834c2b6630a83064182072966317bd05ee9c204594e0b0d0fb182a0ca0616d3185a885c6446fd75318bde9c304136617eb048d87d8c2f260c8328185c4c63c360b1b3098c306c48a141318bf685e4afc630853044d8a78c668d4e3184ac82712ec630a4913bf857cc17ba2386bd18c2bb418ea1dd6b518c2b2410d2094d066e548c611820d80b118c35ac4eb542318fac85ce417f95c31863a90202d8631fb33eb0530c61ac23186ba18c5ef410a608e30fb1940c415460a8305a98b6fc6ebd50318bde8214c1afa3f7f0bb5834cc678d4fd1857c82012efa31fbd06888915c1476163b049d85e6c10b61e5b0ba38791c2cf608870f7687de42ef2098d0f018790c17f945d18f5c90042f3a309650b3282e5c2cae0d1104ac8915c50ee09c4bf68c2fd43fa226c0b768c30043f7a1e9906cc8265c2fee0c0f04878223c2d1e0cfd0b8c91344198631830b07823ac3f3a1fb320488282c728544d18bde8214cdea2394317138282c3c161fb30539823ac3d362442b7a8d42442f9a6b510f8e87e742c1e4e411cd356d4611ba2466b5a8d85442c1e4891040085ef42fd6081b04d987ecc3d66176b0b4582caca5820a7906be858e41b060d810bda8c502c2a30a0d224883644159217bd06228784414da09512ac89a14411c617eb0ff5826cc1766080b04c58212c3e56176b0b55823e43f1a1f4d046e85ca4e5220d7cb428c5ef4e322089b064d82a6c2d3609b305d987ecc10e60c8b041582aac2fd60c4b047582e2c19561f6306be823e43f1a168305519ca4457be28471bc3556462d92177b0fbd85e6c10b60d3b0eed9c042e323085306298288c180a0b530bea82254146609d306138589c2f360d5b0aed828ec11762740b948c5b2416d209a9069d85e6c2bb616b10b6882bdc3d460d950b425124610c60c450f08829b4f22148918fb18ed0c15ed509185878ba0cc021409184318250c1986174318c18583c2ed608eb04d987ecc13960aab0b358282c11561719062287844c02217cd053687e34d8220bb53f089e4463d621ddb042d87dec1b8e08051261822543e457e11856485b241b2209510ba682d34144608dd1fbf85ca416d2179504d485b541a760a150bcd85dec18096c118b6482e3460420b070f83825442f360a5b069d82f6ce02309a92808c20c42d616011986b82c3a80230a4d2da08230c193a47a0a7f0c332411920cf113b859f8614aa09d2a3f0c7c54f7c30cf12cf056f8610a60b530f118226c13661eeab1f0c238c2fd60c1b04d9821cc2f962ca704ca85b54b6c21e15138d567862dba0d68b4f0c84543d55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7229069d82cec2e761f3b0b46836342f36085b052d8796c3cea0975056385e1c18b6168704e18790415fa17830fe88213415595ef9a5bc9ebe42d1a1f0739148296c12a23ff8bd7cc30042d921fbd0431879d412ea5f7904d4825443d6215db05ed85e6c14b60b9b054382e1c3e0e1e4106c687f4413861783055682bf410995f798600834ec2e76179b052d8576c18b616b12dbcc7f443c816b79868182ff296f316c9056387b1c2f360a5b069d82f6c135209510f585d5e63da67ec8aabcc59e414f20c591d365e5e6133a0876acbcc2dd4104169798fc491744dda1717986228254410096179864585a2cfcf309b30fd985dac1136081b1e21559e63f7a0c530ba38309c17fa0c9304e9529e62ef61f7b0bcd8216c1a761ddb30e4571e618ea56e0b63cc2b24b8920852ba3cc20042f7a7079044c832643bee170f3edc831e2e0f37fb937dc825949f714079866891f82ff73376104b28a3aadf7309652cdc53ee62f7a26d704e582f2c2f9609b30fd9821cc2ed636aab9dcc5a8c3ec553b99233836f2c773163b042d8791afb730c8b0b45826cc3f66089b04b58206c8b7342490fb15e6e6b9621f62acdcc214c51d60bbd06de9b304fc9241b984d9834cc54215eb98bde8214c2cfa1e7d067182b8c2dc609e30f298254c2e2e1e37069b8363c133e08df055f87afc10fa0a53206c87ae4be7270b904b28364c193a47d8b85cc2b243d920c9d04b2928e41b255f398fd083274ae7209652b6c55ce612ca7b39346c825daf67375d931ec82b241b26091b068d82c6c13660bb30fd987acc10160b4b04b594b042e520bbd0aef87d7418d208dd0b8c830fc7c7e0c750b36833242c76093b042d8796c3c8e088704e3927842bd94a39840082b2412360d1b058d85c6c13660bb30fd9821cc3d661deb056582f2c12d6081b0f45836f43ec61679053c82ba4107a383eb7ecc5a2c165677d98b3c829e4ed820800a3ecc2b2412360b1b04d987ecc10165cd90b9458f661b26091b04d987acca5821f9d0aef5d76610020ce50fb28977c1b261f6f0ff785954123636b904d9826e42e821eb30ba5836042c421e24ab6cd32641b2566d9840082fcc2d165ad98b24829242cf20a790b608cd7ac5b30ac90af9859ac57555cd9856482f2c12d6081b05de87d8c11c60c693f8085b52d1b3209b0f59826cc12360992b06cc57742fd140d9856794ba412ee0ae52ac483274c5325b9934ac824d4521e0d3b0b9d8f25c2f360a5b0497821ec18b608c70fbc85de42f3249590fb785854b2b316651b5c5a566a2b20992a4acc30046aca1fbca8acc2004159216c9048d8346c1636171b04d982ecc3f6608730f598202c1856096b040d85cac177a0dbd0fb185774194617dd0b94836a411ba0c3f210c9be643f3a15df0f068c7dc3eea16f5069f82914ec316f998522980a4b83215df069f91e66185a1e0cbdccc29b46ad55b998b8c9b26413260ac9048d8346c1636171b04d982ecc3f660873040585d2c3bd61f8b0615827ac12d6081b0b958fc84177a0dbd0fb18238c1b5208dd0434831a42bba0c3f0f1182914cbd215df0fce980a2c5336c99324c50a6642fa7c9990c8831b4fa416c9984c99326616361fb304b58dc6ac9330801056485b241326091b068d82c6c2e3609b305d987ecc10e61eb3040585d2c3bd61f8b0615827ac12d6081b0b958fc84177a0dbd0fb18238c1b5208dd0434831a42bba0ca30f11830fcdbd27fe90aef829142e3242190f0687dd4185a0921069f9d8661b0221910636825042bb6179b069d82e1c8ac209a905f487ab2843308010fa0821d2b83316c910c8831b42bb60bdb1c6085e6c14b60d3b05c3878ec135208c91af5827a43d597fe9860085b2477a21f9d0ba38231c198e179b052d8356c1476173b04ad8a43cc7d309a90464833241a123e0cb6f4c29142e3265e927948577acbd308010b6482c342e1a313f043a834fc2f46094104e08864417da1df90aed82c142e0a179b0692834ec8ac220c50ff752ba668fe0c00b974d30c4100152e986b2963a2c5d31fbd2854933a46e0642310bbc533a610f60a7b0bcd8296c1a760bdb1fd3563a6fcd250e8b474c34c4c8925048b874c248413e950e9840082b24133a0d931faf8246c16361f1b04d987ecc14e61eb304058262c10961deb05e58206c3fe63f210fb18238c15d2083d0fb4833a42f4616d505248312416820d810f108221413f208f8bf34c2914bb5215df054e82444b8d216351491834ec2e76179b052d821ec18b608c71de893f24bd515c69856487e4c7ebe091b068d82c6c3bba09b305d987ecc1a7e1deb05a582f2c12d6081b053682ef43ec61fa90634823742f460ac50b6a830fc2d2a1f6f285499ca43fde0b652554576a63d3a45a90fc9536a610020a490b8682284565d45a984008246c16361f1b04d987ecc14e61eb304b587fcc79bd5ea98bbc93524125e0baf05ec87fbc122a16090f1285a54e1514aa998c0916c42bb60bdb05d7824bc2f360a5b048a82e6c14f64d490bbc87fbc17b216090b4a8e852e15332150b6a542a62e8e08c72054c5e6c14b615db0b9d8fe9a9e53166d33945dca615ba15ecab94c58cc2f25672986008291412223bd10ba38231c198e179b052d8356c2bb6173b04ad8a48cea531eb11fe09e8a2ca5315db1ce185e6c150e0c4cb494c3004188a1eb10b58859442fa21e40bf14c59b42d1a0b070f8385e6c14b60d3b05ed8b19af4531e510f20568a616a22035041a82012e4534bc90b64548a6100217bd044c85a6412021f0105bb823942dee0d710f0a8231416960bb30f39877cc3cd65b48b014d7d2418ea166d1f4d8794460414fc9860087ef46e06177923e4c2d641ab23964ade4c230c10f16bc98f2888d7a97930b070f8385e6c14b60d3b05ed826a452465010a6e4d7d242cda0b070f8385e6c14b60d3b05ed8a48c3d621e511f4d5872652466880a0e4c26ccf4c17ec9846987ef413fa15fd048b858dc8e1166c9860085b2410e216713d185ab26159208533a64836f4177a75310b99831a45bc2) (ReplayFast.packedGroup 6 0x8d9231ac5ae416f17a35983b88642b46b0d711fa75a8d671060ac8a51ac5ef42cbe2d271bb0588d61266081ca11ac26cc11367570ae1ac5ef410a60d7d047587ecc15366ac905a95e0d63e860b9eac1ac2ddc12225f88a41ac7a74d71170358564823747efe0c3d0b945ff56159208530594827942bca1de505f285d9c11ce0d570efb8207c2d3e0bc90614821bc2cca75553cea87d0c11861e1f0527824449a4979d592d898d5480aa09b723aa85c64bdaa1e1f0f0894352bdab17bd0b4e95354a5826fd90fd98206c3ec64cd504d985dac1afa0c83054185e4c161a171b043985caa99ab0c8b04959df62a9ab17bd0f59831cc13660a730bf58246c15d632a4a86ac2cbc2f7a3a5d06be85dac136617eb0fb182e8ca6aa171ea3aac36b42f5a171f0f0f878442e3253558fce9ee62c6ab0a4f2692935542f5a09110f0f53556c24a7d88baaac7ef4128644553eca82f64188625b133f298494136e4255052782cbca4aa3bd10ba38231c198e179b052d8356c1476173b04ad8a43ca0895255b1c287fa4f5294255843187ae42e323f7506e182b1c2f360bbb15da511562f5a48a50f0f8293c2f0a405504db87844f7294055850c826744dae09cb05e59de5613661fb30f5991e56413666d8bdcac5c64442215db05ed85e6c14b60b9b069d9cc52fb2b17bd38f287b543baa0c55042a82cbc1b0a67e53092826dcb52a1e1f0b4e9ea54f12a3a5d06be8851415d61fd905398fb4418e652c0bd4ad4a94149d5a95850699254149e3bd10ba38231c198e179b052d8356c1476173b04ad94112c92b78950fc49c252f12b1619136b91214a10209cab84ad8254193a6a14b04ad74542f361edb069d833ec17f61fc704a294c542d4a1f093b0a82f6c14b673158f1d94112a62b1fbd0fc18940c2f3a0a92ae8ac7ef42bb60a3b2822888d41676173b042d8296c13b617fb041382bec128a761506108aaf42d4a1f8305495d85618021e4111d287cc43d620a6d05185a8562d920c5305cd8316c2cb6330f0bcd8296c3cb6177b0b2385cec1af60a270523826a415f209d306b693f94b2b20be30fce833c43dba16eca7f2c5e643f32717904e759f963f4253e520d28293c890a0a190f08826daa7cb612504db9f624ebc97de584d987ecc2ed60b2b1cd85d7963f7a08632b4482e6c2f360ac706e182df4178571e58fde8218caf4a0a4f0bc294b943f424485050c826dc3c225689243282e6c16fa179b05638370aa5cb1fbd3cb282834a1ca26d722428272c13661eb3104d826dc2e3267650fce87e0c4cfa33fca872c7ef43fd20a190b0c826dcceca1f8326b287c744a056765982785e6c14765d65282282cec2e76085b052d85fec15f63f8eaeb2c7e6c689e165aa6b2c5ef414261793048d890d416357965860085b243f7a08630f0f98494136e5fa50ff49219416fa0c0304018370c158e16c704e385e6c10b61e5b05cd834ec19f60bfb0bad824ec128a3555045282c243e12094904d48790414a20820a432c7ef410c60bc3192a82b1c3f06252eafd2c9b5c890a09cb1fef94b02af4b1eb929d2896c4fe4a5ea50ff48a43cec8a09b6a9d2c7e84834a1e1f0b4e9f624143279890fcd8596c10b61e5b0bfd85bec128a0ca504528284c2fe24188a0d2cef447e0a2f8eaf52c96c4fe4a52a51de885d1c198e179b06ad828ec12b650453d22826daa54b1e1f19e285a742c3226d704e58372c179617cb3252c26cc17661fb3043985dace26148a584d682eb42f5a0d1f33948787afe4b1fbd0431834ec1676173b0bcd8216c14b6087b056385fec15f608c706bc8251477a20c03065287e0c3d854d25a7c2985143c3e17ad3fe282f6416720b2f06c290494a24b09b73092c2864ec89412594878cf142c32762531c2821baec4b0c010b64999c4830a087b063d85e6c10b60b9b055d827ec3c826d8504d9859ac2d3a1f433b2282ef4136e1f5d257482bc41692557105849fb1412d209a8bfe2c5de410f60c7b0b3d85e6c10b61e5b05cd82fec184e0abb04fd824ec524633c50b0c87e14b18a16c90fa19d914136e4ae93162987142e2a09a90584822942d8a0b48b0e2dfb143de20b48bf62c30042d920949058487c2413521e410bac87f1416da0d6906c885d443ea22c34b162c5b2418a61ed5062a8215413a609a9047882d242e4a1fe305e25631610de5d4504db92ba43e3a16650fa189b5c13960dcb0be587f2c13660bb30439829cc3d660c6b06798306c16d672e904719ecc417795d458f4e8238414ca26d704e582f2c2f9609b30fd9821cc3d660bf306799a3a2c28b5a4504db8286452464a4512d89d916f48a564586b28b7845b0626d6bd22c35945b495a4594879b114948b0dad05d687eb42e3e0d1f267497116a70a1778b622c96c4b08a0b9b0bcd821ec2ef241853fc256116c08a167b0f2d824eca08b1f9d2574581162ef223ab3fc2c21bcab0a161929c253e1618021fbd069d85cec2f360a5b043d8316c118e45490fbc54e1617b23026b1c2db614136609cb0b3289b5adb0b17bd0bb58ff14441155858bde859944dae09cb0be5826cc10e6176b060d8b7844c1141858fde87de42ef223ab0fac85ce4410956858bb58fb44136616f5049582c32d50b0ac90bd483452e50b0d650bc954a161aca1f92b142d6cc42f794285ae5887d8c4ad60dbd042982f748d61548597b59d4c2c90b6989056451216193a7478bc42c796c148d58859ef0832ead10b3b6304295221618021fbd0b5a87ad4be0a17cebf82c57c44d055f05a5828217ade0b0c6d20028864471820bdb199f8296c3f5e1e3b257452c16188a1e113f1454c1613461f62b182c2b641041430586008ca042d915d05860087ef4eff20bf50efa92814163229233914834ec2e761f3b0bcd8296c3cb615db0bbd8316c16f61e410b28825d4171a2b7b0bbe8300c6a4d4a05860085b2410c64b792002826a412a21eb10aed8776c2f36085b05cd85d6c3c82097504f89b04410420ad904e1500161a765f790bcd859442bb61eb0bbfcc30043f7a08632f7c82c645246))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x377f18c15c4769b920be7061f87e7c3c1e0b4f068f8575c2fbe1785220e98874135a0dad200e9b8b4163272292f5658876b83a08c33e0ec2594c0395c1d8ff482864728608773dcc8d39c17bd441d86d2858d4803a501d1ca18ee5c4285501d9dcb98076193a5484a00ec3004135a0dad371693fb6bd5a7ed1058387c1ce452179b052d957d2d7db17b30475978b2e7db0c010b648314c136208710638859c4114e1e970bab82b5c106e0d3705cb8775c2f0a0c752fa482c1c2e0e08870bcd8216c3cb60c270f23824eccd921eed056e82f8c13a60a332276836942c6a1749064b953b499db08c304ce87e4aa9db08533276ce11c123544ed84008915c14321e650461826743f26091b0b8d87c6c13660873053987acc3d161ff3104d96b62f6db1eb905229b5b4d2da0c010fde87a641332090f271682de2dadb0c010b6482a442d2217e70b3697d2455820cb0b4b6c30042d92512d3ed68290410e2167104208775c18ea5f49058385c1c110e0c870bcd8216c3cb60d5b05dd85d1c3c8e17c7049d879eccd921eed056e82f8cd0da245704ce9feb2d0db1fbd0bb28239418260b7d0f01918d2ff5b1fbd0fbc85de448ae1e0305ec8359417fa1739062b8255c2e2616950b0493f3473920924bed6c3004e15a0be7061f87e7c3c1e085f068f8575c2fbe4aad05ef829b4bd5a0b070f83977d4e4515ead860087ef4171a0d8d04ba879d43bea0bf5184256ab615ca17193dcc52ab61b5a62ad06c282abac55b34e71ca183274e95a0ba30557532b61aca5484ba56de2b4a95b1f633256c306c59063616bc56cb7841a8670890fee8fdfae15b166d26e497d24a69217350b738335c101e0c1f04af8237c2f9e0b070f8382e142f360a5b069d82f6c524616b13944820c414be08af06d682e8c3bba0c9d17b59c224781e2de11713544b63f7a1dfd059b93724147d5e2d98c1910b2dc5b4dc905ef538b65f6e5f48bb16c2674ac5b0d433316c36f417ba3f7ebd16c5ef42cd609b30bb59f8c411060d7cb116c314c2da67578be16c5b2418a617e5040a8373c9c620c6eb216c7f446909442d904d91212f05b502d066e836f418d60bb30f35540b6d902271ab016dd5e418a5402d851083742ff9b0bfd04e987e8cbdc14fcd86b282e4aef9b085304058782c13660a730bf587a6cdb994bcd8429859ac1ad609b304398226c18366dcdae6682d4a9b9b788506b65d73618020b9b066d8f57a8b9b080104c0824043e0248cd3b6698b32a39b0da50bb28239413ee16f715a7878545e9d76cd842982d4c1aca16310fa18283c3dc2538d06d1833daa59b0b95064258b3610a60b53067b973361b0a0da30fb1533362ef61f7b0bcd8216c17361747063d9e6249f9148cd84298250c16a60d652066c784c2f257f4d8f7585fac53616f4d842987acc2f6609b30fd9859ac15364d70ada6c2ef4b6a20dbca5a6c20042f7a1f35045a87832869b0d65395a9c7d4cfea710d32a682e7ca819654daca687c64181e4e0caca6d053412861f6306c2833dc3e5e4e0ca0a6c20042f7a738d0b9a87cd4116a0cb50f7382b5c143e1e5f05af87d7cd71a1e4f052282444ba1a0c5f2e06859ac3cd6096b04d982ecc3f66080b0b5582fcc2c920a493fc693a2415dd7f8d856485d94101217290fd4835c417520a6f05a698ba43f3d6b8d8bc28230c3ec5738dae0694e361002166b0f35825ac13660bb30fd98202c3e561eab061585aac3c360bf30b24829249c1a0da70f4b82fdc101e1f0f05478263c1202650d052282444b11a0d0f0fc682b249d12080904fb85ca42eca0d710fd482ea43f6a16f705a6955d43c1d588d856493a2410121ddd04fb85ca42eca4f8506b88a48c2dee4185053d8296c17b6630d0bc68783c1a5a166d0b6885ac2c61b23c70bf18784c771d5d0d8eee88fecd3c2162cba86c2e542da9550d8af98f21aca1b08010bde8226419320b770bc287ee2e21b0c8b0b4587a2c13661fb304398202ca7694e0dbb188202414125c0d040082b242cd6096b04d987ecc3d66080b05f9887cc1b015c0db258826cc2be63c8729dc55036141e400d3b18510361afa161305a956036198e50a906ad8256cf311500db4fa9efd4e111400d8bde93fd4e1126ff59f58967d29feb0bdd0bf68eb9cb3e967f5848d88fbc87697bf58bc29a7d451d6176b0475826cc3f6615f3050599212bbeb0b190bcd8296cfda255f585cd82f6c3c820a510f58567d65bc21792b4fac5e1463064484b8fac2004f1ea080b0505826cc3f6615f30415824ac2cd662d90bd98592414925e7505de836f499ea6b890b8682c343d8208a106c0533d6100209013fba82434644e0874bc7ac2004b76a5e7538ba82404c6ea6a352fba9fdd617da7630afbac214c121a67753242908d42cd567758ef982fcc17661fb30615825ac177a08dd043a58dd61b7a277f0b35826cc1136099b0fa1995d2aaeb0a453174595d6161a1f6304aa8214c3fda1f3305a95c5d6acea6b8906de85c34f8ea0b0caf3ac20042f7a1f35045a82432aceb6b890b8682c343ec60d6305c29f1d4177a64850f269e2843be57c758400859ac3cd6096b04d982ecc3f661eb3061582fcc2c924da90f60821d2a0eb085305869bed41a660c2d3bda5bed64efe1fed0bc95ded62f461deb04d9857cc2cd66484addac2cac2e561fb3043994ed612d617f32a5a50ed616361f1b0fd9829cc12d61ff32a5a556d618ea5534b2dac5cec792e0a5b04638ef42d36b52c1355a526d6cce2418527c2821ec7bc26688bf5ac591418495eb5b44082d4410620af921828bc0c3e2a7179059185762d56b17ad066191212e56b17eb040d8306c13661fb304398202c17e60d6b2a5ad92141b7964b5866194b04dfb178b58fde831d43f3a1ef10664828ec2c76093b0bcd8216c3cb60b9b0ba3827ec110e09c71ecb85a3493c20843192a8300c3f89633585a085dc2866b4f290472974d62ef249590fbc534d6173640a9062d554d618021fbd0b1a85d94432215db05ed85e6c14b60b9b05dd87c1c3d1a0bf50efa8790417fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b232391c59b4b6457b23b5be8775ab6470c752fa487bb477a249e0a991c5b2418a6682306ae82d743dbe171935be87f7c9c460c75389e87bc416de0c9d3c2e5c48e2d9a17fd04515848e188a203505a88776c5d2e1ecca711c369415ca0ce50fb28233c16de0bef31f08288ca7fa0c752590858ba84470c013f688e16c1b196c2386008e5c477a216b1066387f44b10178239f108af0470b568238ef697f0cc04570238f8482c2486096023864e972c44e860caeafe1c30042d921fbd2e6185ad43d6a09b50b0f85e04b80617190b4682c1c2e0e1f07044385e6c10b60a5b0f2d834ec170e16db05ed824ec135252030b648232419922b410584827a43bd20a45062285bbc11620cad04a7822bc15a20a5f0bd289d0c2d2a0a4d0eee96d82b9871719250198c0c149a622d29019690cf48648c33e0187c7a91870c010b6487ef418ea469d2fa485a34ffd20843192a895ac180617fd33219050c1476163b0f1d85e6c10b60a5b05cd834ec2d760a8704c382f6c3c8209a91fe0831343d420da10aea85b347c2e17e8a0a1c3004119235eb06d087e6c181a085b04835990e3ca216f11dc05e90ef8060b3ead21c314cbf060ad322215c90e18020c75234e85a3417ea35eb0f20858ec2de2085b0f2387bb288870c9d2e4e972c44ad616cf0fb1836f4148a0ca30aee97062bf075783064e972c44e86172eabc1d3c0cad3a21430fde831d48d3a5c310b46877d417ea32553c8187ff41a6a15d50fea9160c3ca27702a2c1c3004159216c9062987904860a0b9b0fcd8316c2cb60b69041885e6c10b60a5b0f2d85ca42bb60a3b0b238789c104e0b2705138291c122a08b1046483324d4920d6d06c8877a416121e7104e9833b42d261f5d0559829a419460d0b1b9487d8a9e074f2925be5dc0e3f7a469d0b78970c42d1a0cc93ff4877d457020c03192a58c0ed6fa0c9d2e5889d0c155d6d03860082e6c170e2bd2aa81c5bc412ea49e10f765e40e18021fbd120c8e3043c8216f104ba833242d1a0a3b0b1d877d42f36085b05fe8211c3c8e1ffd06b687bb29407166d05369880aa4070da5300e5880ed6fa0bdf3e01d6a74781d5c038b36829b410be2cf7052f5500e3ca265290f585100e160e1f070bcd8296c17360d3b05ed94df2c007166d0b3a87944bffb429d0f585bff62d920b07044385e6c3cb60d3b049d8ba1c13516bfd84008360451b216e0a9fec5ef4d5fa0a391fbf835f4c3fa09953618823aaabfb080104a085bc43ca20b7506c0820842f322d5ea8fed1bf4db3961fd8bde8214c1afa3f7f20dc85daa9dfb085b0b635dbf63f7a0c030401820828dfb1fa122429a3c2b5fb165131825abf6c2f21f99043c5cbf618020a6d27f658bf614da5eaca17ec7f4411617cfd9b81821ec14f6167b0bcd8296c3cb60d3b05ed824ec4e8168fd869d85cec792e179b052d826ec10f60b07062d8231c3ef2177904c6925643cea09750eec5adf6193a71b0a5bec2914b559737d854e932b2a6fb16c90f589a4a47d8d7d7d8ba3879ec18021fbd0bbc91f243ef1657da3c0835949181797d8b648314c3daa1f15044a826a413a6163d05595f9f64afe0b48af3ec7e743bbd6e7d860087db416ea7c5d05a4599f6180216c92ede95af415221e9104c885f9c18ce585d3a3e87e84890a4c7d8b0887e9ae8fb5bbd042295214f0ba086504b382d9c162a1ef104ac820143ef608fb042d8296c2c760c7b0afd87d241af21f2504e256ef63f4e715d0ef3831d42e320c450b36934f2fb7b17191a80576f6180216c90438831c414e21f972c2e9baf43e92163b042d827ec837a5c9d05cb506f6f0ba1657058a938c2dd7b1fa1224285844172d56bda25e9dcf42c5e1fdf2c2e98af43f4244850b088233ac57b1719062282d44f0ba48dd05b7878fc3de20c6d16bf512f6be7a585d245e972742c9d48bd8b8c9e17418de1ef106648a1dcf8595f3d8fd0912142c22164ebb9ec30043f7a5e3d0b5a826d410be17cf309e821142c22171905a8934f418da5c5d052f534f63d621ddb042d8261c139a1ecd051187d746e4e08e2b89ec3324c7720aecb09ec253ce2ba48850bcf578f618021fbd39ee87a6413320d9905c78243c11ee5bdd2c2e85b242e320c4505a89bf741af2087b063d829ec2cf6179b042d8296c3cb60d3b0fbd82f6c1276331704028232413d25260b7eec5ddce2ba45d10b078319446fe1ef10f7b56f763f4244850b0885ddae7bb785d2eee87e84890a6c9d347857776faba0ae5052285c64a3ba082f0f6787bc4199248dd0f1d9e8d4185d51dd860097374107e1e6f0f7882c5412b20cc92a42821941476163b04f785e6c10b6304105cd825ec3ef60af91c125737616a270dd0f789521410ca1faf246e825bc18da515d378252376c95a3a16b86ec30042d920cc9051d858ec3c76179b042d8296c17360d3b0bad82aec17b640790f98826a42fa21e4106ac965e2fabb5c9d2c2e85e3c169e615d22ae96a7463ed455d8b8c8311416a2569d3f3098582e2bb6f4d34da5457610622e7eb0aec30042d92178f05a785d3c18da171906228c604800a38c10eed82f6c10b60a5b055d878ec80f263e8be2ec34243c815c5d842996a74c95a0dbd047187d8c1a665be0bc2ec5994a909585d86d295212d0bb08f3067982bcc1366087305398226c1ad60a1b22dc53e762ee61f7304d982ecc2cd617eb064d916e2d73b08010f18834c414420bd0b1cec5fac183609b30439988c2db3b1fa122429c122eb3b0d330fb1556762f7a1f6315439a21480e217a2b4cec5ef448860852b8cec30042d921eb11c608576c3c82179b0fb88893aed3b68850fb155a76f83a5c790bc751a76110e3f5b264e56a762cd60d6b04d9821cc11360c1b154350a7617b632c10b465727612ca5484b64ec2274e1614c9db2f883322e93b0c010fde9b5b4a25a73ed388e85cd42d6a1eb50b738335c101e0c1f04af8237c129e085f04c685e142cda0b070f8385e6c14b60d3b05ed8a48c3d620d5139148297c1b5a08af1ae582e8c781e394317138282c923b) (ReplayFast.packedGroup 6 0x6c0b8bde8f21411dd740b9f5885ef2a81765b514915902e2ed60aeb04d9829cc18e64cd4a405c20042e820d410efc5802e2f7a0b1b0b8d87ecc10e6081b0f458eaaaafe71eb93ec482b94148a33c535f9c7e74747a23992e2254fce9e522396b1f9c33c42dba713cbef9c364414d15df3aa7987e24fae665f3143f947f2cbe76b7d040082b241362169705ab8335c3fae0a37049b85c043f921ed70b8c9f3cc2f2e58f30622829b4800a601d06d28259471820d971cb89018af9e735410bf5826cc113674f3864e9ec22a9e7737d3ab9593ce3f4209113a248365ab1e717bd05eb8c55c6d1e3b710bf5835f486e63d5704d985a8c137a177304c58212c3d56164d047c858b41a5a0d8329668274286e71fdd1eab5f5ce2d920ca70454947f4f74575738fdb85a9c112e0c970f9b85edca3fa5662a4b9c26c4194e169705ab8335c3fae15d70f6b8225cb8f21796ab39c7f8cee516673b9398230c5bc217a70fa78365cd0a57273ae3990a12a4e7085305a9878ccf8e717e304c9571ce6ec2166b0f35825acc94a0d6ab239dc3a41001447385648214c3bca0be506ab9d6cae0e709cb0fe5826cc14e60b6b386057ece2f7a0b2f1d2e835f2ef670cd51ca182e4c8f6729c904055eece18020cc9146d828ec127616750bcd8796c173608870f2082fd41b1975b385e4830a49a4a0a4ea2d9c2594b79179b38fce91a74199228db06c6828ec2f360b9b0ba3830043f7a09750f3a879043fea0bfca359c2ef4e06a0dbcad59dc2cc72856ab3840082b2410a616d5048a8919c16a61e130bc98246c13661eb3040582c2c2f5642b0ac59c2e142f0a178ea459c344c7efd70b385058782c3f660a73047587a6cd5a56f3385d69c6c29e671fbd062187e0c3d4967338fe29692411b57b338b3a8eb0c115a1e8ca599c30042d9267291de882f7c2e8e08c7066385e6c14b60d5b0aed85cec12b616b10f5887f4410622a24a899c7e748d3a0cc92f568c6c414756e33bc5a82d3a9c670b530bde82f741b461f330f89835f2b4670ac9042985a542fb25cd32fe9826cc3d66084b0b2585d2c113667530b229ed4c2d161fb305e585b54122a172905a985da41b461e84afe9c322c139617eb3e69821e2afa7166b0f3598d4c12d57bd3862987c54166a0c55057c8274c2e462f02a1e9c5eb4113a715caee9c5ef43f7a59d3043c85e64120a0d7d05919ade2b3a717bd051c835f293a709bb0bbd97ad2a3a7097b06bd85e6c14b615db062d8dd3c630176d385fa8a16aada71e9519fb59b4e3ed26592a369c25444b0a1eb0ad69c31b47fa96ad385d69a6745c4d72d3b6699094aa5a70dad2fd190b4e5eae3942be69d134c2da95cd38bec9234ad9a716c90bbd929e42f36083111275134e2bf23b4305b15634e14f2606304425234e10160c0b0505826cc17661fb3064587d2c2f661e4b0b229ed4acea7164b0ba59fad2f6a70801053c8af7c184a52c10b109aff2c6a709b305d987ecc3d66098b0b2587e2c1696168b3f295154e2d920c53069d8309ccfc209a8b8a9c5b241a760bfb39d1826a2fca708010fcc821e45abe167906c082d041a825b630efc879142fb20cf8b929c7e843c226ab50b075094e16a20804be29c368c172a16d50f998a55c1395545384b885ca2c8a716950bec8a10af0a70a9d28295614e148a7cfcb429c23ac3f660a9b37c95414e63061e65280682bac78da209ab7c9c214ceae27088bbc9c598c86995793b4248e89acf27209b37c451e4e2bbe17ad2f5c56e4e180216c90b6e826a4106208b1252487944159a1e4106d0832b2eb27600321115564ec8c66712b2c9ddc4cef2a4692bcc9c7ef418a609fd0afe85f0c3f86082306118785c122e1637054782a7c2efa22cb301651a4e14d6096b3bc456a4e11864c9316f052a4e2f7a0853057185b8c3dc64fcd0bee82024b8e14c93840085dac3ed60ceb04d982ecc10e616730af987eac17560a490624825b416820c1d049087b82ee27086b0b359de22ce2709a906a885b7411620d690fe8827c43c815313b5f182864ec260da52d0982b2411861e4f0bb282bbc2e2616090b0e85eac3f5609b305d9857cc2cd60c0b062482ef43f521728bb09c230c1aca1e4f3ff19284cb42768491bfb96f8a942770130eee82f7418be24871423826cc3f3e16730b1887b84148a4d35285493a2499d24d4905775c04e1b7a166b04d985eacd5e17fe385de859ac136617ab044d8214ceae2085339d882072b7c717dd3fb15af8e176e2b7731f18291466ed63e3a37187fa410320c190b0c82b54728634010605826cc17660b730555826ac3f3a7b993db18317c3f3e355f0b118318c10a2162d059e82d328dc708c30b8c877b43f3a60e3367187d749012089b04d9859acb1c56ce385de859ac13661eab044d9ee64bec60c5eac71c36f4781e0bdd0bee8a11ca01160e386c287cba81c70a0d3c1a5fd8e10120c1cafb1c214c701e0b53063187f742c5967638b0c8869a8ec7099505a95ed8e2cda356aadb1c7e6411896b63ba948300296c708530b4e992b43ec609a305a98226c1366082b0495859ac10ea479906de5e58e18025f490b369e08a92c7169519fb5c58e180216c906a88794413521e41042a85f442fd17663ae589d0c2acc716c905069298cc4c60aa922d1859da94c716c906549168c1b6d6263afd1835dc3cee6b7d043b859b4a0c67c1d045b5918e180216c90f94820c4147a4a4935e4822c2a0c767293db65818e805a0800a031c3114a6f97fa386a88d19abf476b7d31d15be8e1aa24fa3867885b7446fe0cc90fea8ab9af74745a325d19adf4121d4ba3852698e8ae7470b09045254e8e17a608a2b1d1c3274ccfa5cb112b59ec243ec65ab132585568e2bea6ffd0b465168e180216c93e518310415221691048b87c5c3bce17192951859b4116215db05ed85e6c14b617470f8397d2477a27c1d0fd354a8ed6fa17e6b151c2ab410063d48be51c30042d9253230520821c418e216710b1b82cdc13ae17190ba4828ec2c76093b0bcd8216c3cb617470f238221c138e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x563b8f4a85ca2cc771665043287ebaf4771eb104188f99ad47708010564836c4176217b10aeb82f5c9e520a450488934d499d245b12c0687de42ef24d492e9a85e5c2f320bd90f2b8215c14ae16150b4a82e94118a2229061251f6eb636559b2fad83274fbb655dab9edcb7841a8608eb190091acafbb72de106a185dac1366166b33165576e4ad6214305de836f411ba4cad30ed9bccc3f3a0896b0edc200415925df32c6d836c43c02170128ad8225cacb654852758821942cca081b050d8795c14ae1fb30539926d412e60af30422827842f2e1f9106985636e1592172931ce89c6c19d208e304d982534750d5f5b840082b24ecb60db10aeb9456c8ab64d5b064e932b4112e54850b3282194acb60a570f2b8291493694d5b864e9e16c112e0d6538ad5156e3e3a1f9d044b83594a90a715b86a190bc2a2b71fa1103b83594133a16492a428d0942be5765ba42d9e46aacb70c010fde824d4521e0d3b059d93e14d1fa179b042d821ec2f76177905d08790c2d71745bafd19d5caa8b75c31322dc2c1cedc2469cbc2dc29142e327b62b42dca48cd6c5485b848897e6ae0b72de1047587ecc15360c9d37c957e6ef6da1f1d27cdda14c5bc1779b96f08350c428e70892e1a940b2b7370a9d2e585ae6e10ee5c31063b5ce6e160e0c870bcd8356c17367d7caecdc35a42be216b6a6cdc2b2459360852aacdc2b243fd20819060c828642c320d550faa833541222689b2b4d8fe1abd37085312e382d4c3fba6f08ab4dc200415920db10bd88225c148a529b338d8575aa5372de10bb5826cc1a961f9d2d5688e6417ae2d9f0fbc8588c2f32608b0bcb5a26e10020ac9238d82ec43f620897052283274c4e21f9d2d568f55c17ad671b8fce9ed8a8e370ac910a185ca2b63709431de8906942e8e08c70bcd8296c1476173b36759e46c143208972d5993ca410ed791b864e90a12b2373dbf05645a46e8f663942a48dc33c4ffd1711b85648214c3dca09e50af28779417ca08e706ab877dc2fee081f054f85a7c3d3e0bc906148594c8435621b8b4e9dbaa843749eb05229cfac135a0dad05d685eb4914a171f068f8787cb01a09112674934d4866a086f064e85994ab6a4a45223985de43fd21719047782f64136e56451d9a5cfae8dd675eb04a19849483d609b72d1585c64d7e575ebb092907ac136e5a2b0b8c94e144c4a57f2a4f5c58643f5a46eb2b75907aec24a0c9d04db834443c3e76eb8fa1995aaadd76f6b3d758787a8dd70ae528925ebaea9d63bd10ba38231cc24a179b052d826dc1476173b3675ca43c3f3a34573ff4553ae193a0a452239823bc10ca17130b6a9c3ae13960bcb04d9903ae3f66176b058d967d2ded70a0d044e995ac459e0b430bb587dac15d609b305d9829cc11e6086b0b3585fac17d60c7305de8c7dce5d27f88b2b5c20041592674b046a833543caa0b553835824a41a52160106e485994f8d674310ff58206cab960bb30fd98786c16367c72b935c214c19ba0b5316df821aaf8d7486b0bde85fac3fd6081b04d982ecc3f66176b061582caca995486bbbd587d8ae0d7080105649d6ac17621fb10b14878a4139257aabbd5d832cb19557abbb3198eac4ad60bbd06de8337417ba086b04d99b32ac7571feb060d82ecc10e60c6b06b59c082eb570ac904299baac2cba1e5d1bb0928d42cd60d6b04d9821cc2f560c1b314287d8add570ac90bde8214cd45642850f728779417ca08e70bab85fdc183e089f054f87a7c17920c293b22826dcde5669b5067087acc18e6712b04d9829cc2fd60aeb0471835f415ea375eb795c5ef4149e5a2b397487acc18e609b3053985fac15d608e306be82bd46ebe09b738959cba41ac21eb30639826cc14e6082b049585fac15d65ccab895d68ac149e69b50fb085ee43d6609b305b985e2c3dd617eb06288fd4411c55a2b8b8c9762ad457428505648214c17ca0bc929e58238c3ec6702b2215826cc1256166b1bef510ae2f7a176b06be82a0c76a20b0cb815c5ef49f9609b3049582c341506568506be53f2e2f7a176b06be82a0c161a0d2b21e582ecc177a0c6b066e54f2e2fd67de5040d50f2e2f7a166b04b5826cc3f66176b14e85572e10a617eb060d826cc10e6089b06b59422ae39717bd3e258214ac3970cf138115072e2f7a08530bb58226c13364acabb65c5ef4669e315704d9835f42fd673b8b565c29143f1d4acb86be82d4c15460bdd06de835543e655ccbac4587d8ad99717ab0ef58226cab3954cb86be821d415ea1e0cbc65c2f743e6558cb9e218226c1366082b04959622ac19708530bb5823ac13661fb30435859ac15364720b3a5c2b24b916654b0494834a486961793048d9f9e41635434b84299d52c2fd609b3044d9cec2ea9717bd21258214aca97418b0bc99b62c82965485136b8272c1b96698b0be55052e10020ac90bde8214c3fd20819060c828642c320d550faa9512c17621fb10b149b12c84971f633e25c58cc19063f7eb625c5fac1366089b39385512e159208531ebd87b943bca0be5047385d5c2fee0c1f044f82a7c3d3e09b72ec58293c971617eb040d826cc3f661eb3325a52e2e2f7a1f630641835f4a9aa52c132055762e148a628ab6c5c2b2410a60a5d0b2e85af42cd61e6b06b59a62e13660bb3043985dac3c366130a0c5c2b2410a6091b058d826cc3f66176b044d825ac10361f632945829742cba16bca945cd824d339628b8f5c9f62415ca33c4ae45c361415aa08d533855d22e13660a730af9859ac3c1654b4ac45c5ef41afa0875054187832a117760b06de5822e12b208c5052b5fc2e12d65f0ba705836f2de1717bd22068214aee170b131fbf55c2ed8161792b385c214cea16176b0475826cc3f66166b048d82a6c6ec20dbd0bc9878cc165e0b52ba85c7abca416091b058d826cc3f66096b0597992c2e21716c9062985d743c7e1fdf0536831d4c2454e0b84299d82e3c660b52ab05c214c1a6629b0a305c200415920db105d883124112d720b93ef85922a417740b0bc95882e10a617e305a98b6fc2c35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e470b6f8579c3c3e09df0eef85e7c3dae1fb739be826741aca09ad06d682eb43f5a0adf066f829149a6a4ce92a8b9345e11ca17652e735545e180258e705c08250416ea1e512b7395f9c8c2e1dd5048c8a48c1a760b3b0bcd8216c16b60c3b26735185e2d921fbd0431886442bb61ddb05ed85e6c10b60a5b041d834ec170e175b055d8791c2f8e1ec73b7e820843d861759042185e0cbf8e16c90f949331cef8e091d06c455f9e3f7a086338f3886442bb61ddb05ed85e6c10b60a5b067d82fec2eb61ec73b7e820843d861e790bac87e0c2cde09450b529b39ae3cf1dd51491834ec1676179b042d82d6c158e17fb257355b9e10021e712f5394dec2c424d7b0b2452b9e10c676fd041087b0c2eb24f332e73c59bcd9cf5b870f775339e2fe209892f53820843cf217593f925639e18021fbd0431879043fa24267041a8a48c1a760b3b0b9d85e6c10b60a5b0aed87bec2c8e0d47056382b6c2f0e0afb0623832c416a21fcf333387b0c10861783395387ab4155a17f1065783334159a5e670f38991ec18915e67bb3383474163a0aecbb33c34f410ba2282b333c7ef418061ffd06bc82ce41a8a1eef06e296e1c2cdd42678b6487ef410c621912fbc8576c3bb60bdb0bcd8216c14b60cdb04bd82e1c15760dbb0fbd8261c3d8e55a73ed3826a4ed4e0caf0f618300c1af20b390f7785a54b20d53a786298274c8aa6203ebed3c7ef42dba0d513f828a5f4cd8d55a78b648218c16a24ea70f619ca9ced4e17f104d485b743e2a0d692f53d35ec3ce20c48a753c2be44e2d76a78b6487ef41086178327e39ca9ab54f1fbd0ffe8200c3dd972a78fde8310cf28d62a78fdb9c29cf94f0cd51ca19b29e10160a0b0f05826cc3f660a73048d823ac3d360c9d34bd5c29e180216c906299b31c3e3a0b9d37998337c850a09ad06d682b7c788e0a450b8c933a49a6a21910aed8776c17b6179b042d8296c1a7616bb05c38211c184e175b055d836ec3c8e17c70f1d87b1c1ada5c270f209f09c16a2407904d483424dcfa0b490bb69f2642e4609d322a9858f47e7d7c27a5e387f3ab84f0c010b6487ef410c60b810b7882dd43ca20b4904109dbf42eb21ec3042185e0cef8e5fc784d4827a49f8f1de90f565df1e2d920c530f9485b7413da429905e98304a978f0c010b6487ef43c8259c705a4826841a120d7904d48300c2dba0d51134187762b38f1fbd0f78859bc2cca0caf33638300c1af20b390f7785a542e2670eb19fb59b1e3f7a08630f618776418860d78a563c59cc1ae652c784d9821cc2ed6089b0b8d9a5ead98f67473a2d5331e18a61f510b6e89a0cedfa0d690af687f4c182548c78b64832242e121eef04d4836a43ea216dd1d9089a0cae8f56d30b3759d1e180216c904d6836b4175a0adf066f8f11c148a17191c60886442bb60bdb0bcd8296c1a761e3b125f5e51e108617a0aca3c2e6c18b6179b052d828ec2e76290f135f5f91e2f5a621aaf23c28348fb609ad06d682eb43f5a6a3b24239691e19aa3943055e9c91e10160a0b0f05826cc3f660a73048d823ac3d36697aaa23d2ccccf75644784008368c52ce52cd059083742908f59871de890694118e0a5b0b9d9161abf0f24673b895be1e100216093a9d8fd3c6d7e1e250f109eceab70f4b8704899dc2a970f0853387585e4c12360b1b04d987ecc11360b5304ca85b543c2a707aa2c3c291452464b32acc3c2914122267bb38fd9b81cfc0e16af38839b41c2ef20bd9224385854850e15ef37a485ce416727c7b05c693fecc50f1f9d063b50a1e10a6169519fb8272c1366089b05a98224c8cf5448785648214c12de793b0af785a54d5f6091305a98226c19360a9b0f4d826cc17661fb305398272c3e961e4b0f0585b542c8a0915061285ca43ed27712b683c21ec14f6179b052d82e6c1a760bdb342d5641e8ef61713287d983eae20f166504b79e4ec10ca15eebf03c300487761fbcb703c2f7ce40e66070b32879bacc0f7a070432827baf40f0c0127c29061452465406b903c3004a7f609ef27c28a48c155e40070f3790614a80f087b053d90aec2f360a5b05cd82f6c3d6216b105e096de2800f16153db687e7410ee4ffbb33d9e9eaeff70801044d82a6cd29209b30fd9829642be617b3176354fee10a67b6d0fce821dc2c121713299d8fd3c92f669fb04d98226c8ec646fab4fdc586c12366ef0b8fdc7c749b920bdf25be9e5e2fdf71f9d2a2d57bee3f7a1df505fa82ff4f8f62b030ba351bee2c96174b0b2285892d5f774fb04d98246cb3ea1f6b067582ecc10e61f4b04a5993eae9f7164b0ba5993ee2c8a0a24a27dc350c2f26091b04d98592c2c8a3a84a87dc350c2f2560fb8b4a91decb3ea17930fb58298c17663f7f06cd9e32a8ef70853048d826cc2ed6089b04cd938caa6f7080106c087acc136616730af98a33a9af715f30ff9826cc14e6176b044d965ee3e36697b96f0959ea92f70d7138bdc919cb526469326499dc4c3f6609b3058d8226cacf76f0b0bc9599ee3c26467b85ee9f14af4f74a7b0429569ee2d921ee906c4529ee16a63f7f044d8350c1a26747abe3dc30043f7a1675053a8c212e8f709b3048d9ca12c8f715f305f9941ec13661fb3048a9c1ee4e364692a83dc214c2be60bf304d987ecc11360bcb1cf15deee4e4608093f9d59eee18021fbd04889ceecbc7643bb04175ceee185e26971e4b8a99a8777580d269a933a4cb7617790b3a829d472c965bb860087ef4b01a4d35267487de4fd761e8d0efa82fd4748d7ebb8f839c8a414b60b1905ed9fe8aad770b07064385e6c1ab60b9b0ba3879ecba6972bb847582c6c5bc25284a15dc29ec89760a5b05ed87ac42d620a5104188859a89770c01043d879ec2f360d5b05cd8321c3c820bf50f465fcee10020ac9047582bac3f660a730505831cce6757b3b840082b243d66080b399dd514c1b01533b8bde857cc3fe609b3053985dac3e366ff4ba9dd46242c122de13c7882922f2774f8520c28a48c10f60a7b0bcd8296c17360bdb35b1578ee4d2e3c9711139502cf475) (ReplayFast.packedGroup 6 0xb62a637c214ca0de0b53044d82a6c13661fb3048d823ac2e2659f4a837c2b2410a66eaf06a18b7847efe176b0fb5823ac19d609b305d987ecc10e615f30f1587eac14160bab04b6906bc2e5279af0b99878cc2daa1e1534fd5e6be159208530f5e831a4c09216d53239988d2835f0ac90f64830f4ee256eaf8564944bc2daa58af0f6492abc187a46933ce79dc4a955f0ac9042982d4ce4d6089b054d87af413661fb30fb4857cce5760c490fa29882ab15f0ac92057878542e52080b04d997e1a815f0ac904299f4bc16a6089b0f4d826cc14e615f304359a7ec3c16591b0b9487af42f5217ed06245f4be10a6452f04d9821acd3f6591b0f1987af28a5f0ac9040585ca418d251cea497c272cf39e0bcaa897c2004159208530b2a9773c805e17330599824cc172a1ebd39428246c1a360b1b0f8d826cc17661fb305398262c3f1609eb040d91a4c3fe60cf905b1981243f520c490b1087b8490161e22a017c2b2410a60b53044d82a6c3d3609b30fd9829cc2be6170b395d8782c2e52620b06b89dfece4166948aee7c2b243d92179505749c9ac3d7965cf8b35825acf39f09b30fd985dac11360b1b34bd5473e17ba1ebcb0e7dca1412361f1b04d9829cc2c96174b0ff985914df0d46cfada79053af59f1e232df0827ac2c260bb3068d85e4ac59f0cd51ca18202c14161e0b04d987ecc14e6091b047587a6c889d58cf840085ef4fc8e1f35045a8340411024b4d33b1824ac165609b30fd9825ace1821665375b56d3e2f7a08530b3e879f419c60ae30b718278c3ca60953068b878dc11be1ebf043e8294c2bbe17ad0fa185a7481b2691b04c95053ee3ee69f732fb967dc193a4e0f04299613c19aa394304058282c3c1609b30fd9829cc2fd6091b047587a6c2f26444f0bd68e3ac3ec5444f850782e7cd2f5584fa8c78283c13be1ddf0bcf82e7cde660cdf2142826b41b5a0adf05229603499d24d3525c7836949a2d4b8f84299163cab1e4d4927fb87bbc139670eb04d98244c710d558fa45b87e24c54d458f86b2821942cca62a70f779e4ec2cdd518f8bd69f23cfc8e4b4d0495834ac1656172b04d982ecc3f660873044d8786c12d6171b3860836f42cca5272be47c20042f7a0981044c8326415321699040782a3c131e0901053e92c3c1b4a08e50bb29c1cc2dee09f7351b9a43ccf024b6319fb85a54594e7cf70fb152c3ec61e48b70fc4987dac61f490f05649a43ccf024b63287b93bc4122a1df9043482ef4979a0cf6b487d33dca5ed490f84328599413ee16f72e7b8783c96c6557506875383e128678352fc48b7842ed61f6b0475826cc17661fb304e58366c14160a9b1ca19f91c13be1ddf0bcf9be4c135a0dad05d68298c15be0cdf05229603499d24d3527fb83694d7ed4ff7a2d893524ba6a0caf0fe787bbc92c6166eb5fbc214c11ca17650b3787bbc16a6091304ca87ccc2daa0c3d0f0a8ec82cbef170f0b2f9f91c2dbd59f7860f9c46ad3ef08010b4094edae3ef0801064092edac3ef08010bde9eedc13020899054c87a9c152e080f05478263c12020a0f0bd6973dcc9ed52f7b67b9f3dca3621f62be7bd58dc10a55cf7867b9b3de979a5b4ca67bc5f34c95a52570fb1593de3c1e67810b7c92d8c1a1e0a453ebb5c3de2f224776a87bc214cc73a782d0fb182ef412d64bcd0fd9968dc16365728a3bbc2b243d92685d27ce94bc4d73a178b25e6826cce1817d778b8c831b4b01a4d352674886442bb61ddb05ed85e6c10b60a5b066d834ec170e08470bad82aec1b7609870f2385f1c3c761ec7353b941dcc4ed6a778b789709c19920b9d06b6589de180216c90fde9f69c3c8209a90fe883424ed4e08c905a482ff42eda1f6d0bfe9f262a0ef0ac90b64836441aa209a905b4833dcef9a1729048a93bc43bf17bb7840094edcfb6e4bb785409f91c2bcd53b7840087a04876f7e470f6b5f6decb6e17ad04ef8777c2f3e0b9f3853596ded36e548505cf9dcdc969969b78f2a82d542cca6eb738358277c3bbe179f38535bade173e4b4d0495834ac1656172b04d982ecc3f660873044d8786c12d6171b2939836f2b96f4b4d049582cac13661fb3044d825ac10360b533ace836f2916f6737040f8597c173e0bb70b4e85eb4969a0d653b9bc24acd6920b2ab39bc20042f7a0853284b8226419320a990b4c87a9c152e1df7040785c3c151e098f0480829f42e6e0a0f04ce835942f5a79b9383982914194648d7391b9495c2f9a7c572b1bd68dc1a6616331d41836f2b46f38a704295a8de132a0913159a5c8de18021e0f33c092d8c1a1e0c6d2c06934d499d21e410fe892f5c43225f790aed8776c17b6179b042d8296c19b60b87055d836ec130e1ec7366b94b5c19ee08e50bb290d5a97af1fbd041a858d452460d3b059d85cec2f36085b052d87bec158e1787057d833dcbdae0c0305fe8210c3d5a15dd25e6836f2bdaf1fbd0431835e418860b390f61827dc1a8a1ffd0b4a8371467ee16f6a96bc35e4167209f7067b85a5476696cd78b6487ef412f20c0332be82ff42df276a73ed3826a291af0c0105c09395caaae1dd50b1a8a48c1a76179b05ad9c95c149a0b7532be833dcbaae08210f3c85d64fe4a43578b7b9258c13ed5d578f38877c42dee161528ab5555edcae1e710ef885bdce4ae0a4d28ab85854cf015157842985b54118a0b331c238352adcaf4397252b5395e1b2216510f2887ddc3c1e3d551aa082454c7394a57ae2b9c95e84ae1e0ea92bc343c134623c6a12bc33dcf8af4bcd2bc95715e3f7a0a4d05ba995f496c60d0f10c89603418da15db0eed9185c2f36085b067d82fec2eb676fd041082ff43cf217590fc185bdc128a16a50b0a827dc2daa1695067b50e5e2faa08e50bb2825e42dee09f720cb8293416ea1e51041085d6c10b61ddb10c892d8c1a1d41978f079625c852e179b04bd98a5c3e620cf7057c8776c2d2a085b19fb87dec100a1f76b14bdb25c10a5429784298576c3e626c978b68833dc2d2a0da3044282d4c414e0c4aac4bc36442ca21f770b0a8f552a12f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa181840082b24190217110648858041b925c8b04b18b7842ed609b3041582aac10d6166b0fda82ef42e9a0cdcfd40c2cbc19eeda81a7cd9722b350371f734fb997dd91020ae50bb2ba2053e02d8810657820042f7a08533f2387d0c11320c990b4c85cdc13ee6a3705a98226c19361e9b04d982ecc14e60d4b0fa58782ca399d8818b4e826743f6de88185cf85a758101c881864eb0205d2020a9f0f4fb5405be01e08185479f91c13bdc081840f82e7cf06ae10125a677c075e029f018efb9f91c3c3daf01fb8085cdcfc8e1fb6fb80c20042f7aa3010480829f4141e1f432fcf9be7c1b7a64b104d9820ac12561eeb0bf59fd3410ea560b0f06830b4b46da301bf2387f3cb916094316f08f25c4d2e176b04d9859ace7b678ad14339ceebaa031f89748082b2410a61de505f2877dc103e0bc90614968abd20308010bdeab8043e6a08b505cf9e0d43c1ae101849582cac2e5609b30fd9821cc1136171b3f8585e4b5c030caf067b9f91b1c0317bd042991b3c141a49ff0b3e879f419c60ae30b718278c3ca60953068b878dc11be1ebf043e8294ccbfe9801057283274ef665eb904a1829142e321f9d3cbf9a5b447320d3f1aaf87de4781e162304b5824bc3f660959058d87dbc2cca0b92cc00c25dc1432099d06b294ba417260943048d82c6c3e3609b30fd9829cc1016174b04b587fcc177a0a4521ff96ffc781e0d3eadffc2b2414da7e07061f8237495261728a1ffc2b2411ca17650fb787fbcb46a3c4f0b94597fe135a0dad05d6834fca9de0c3ea4ffc2004a4fe4a7f2e7f90bfcb5fe0a81058b933fc135a0dad05d687f9ca9de0be6ad7fc2004b3ee43bf0f40824dcacfe5e46a17fc7a9c152e43beae7fc5b9c19ae43bea67fc200415925e7f0f888324412520b1706e4820a492fe0ae5064e9f5fc3fd20d55052287e74f2fe1fe70eee90dfc17ce3a2f3b658b78418c61f6b10c3834b286ff166d2a6f5f5fe148a17190fce9e5fc3fce3c0f0b358d094b539797fb97e829b492365132a4bfc2a9c1432099d06b2932b4cb9e562caf3fd67dc877e093723ed959fe1b4a0ae5044b82864133a4d7b2305529fe3c2e0a3721df549fe15920853052e859742e1e165f04af85cfc197e587f223fc5f7c175a687eac3fd6efcd0ff0c9d243fc5af42cd61e6b04b5835ac13660bb30fd9821cc2ed61e1b058d8306c5bc22450addfc26b41b5a54ef0b1f5cefeda0e67292c0697fba877f59f73e1f87fa410320c19050c858641aaa1f55066a8e50c10160c0b05058782c13660bb30fd9829cc16e6178b0bf587dcc18960d9b047587a6cd97e09ad06d682eb4157a509f3cc9994fce48d6cbfb09f9ccfc897e7993329f8d39a897f08010bde85cd43e6a08b5065a82ad412fa0b5f0faf8340411020bb70fcf82b94148a166d33949ed8c3e3a531317ab5ccfeea7e173505af87d7c18be0bb70fcf829b495dd753fbcc99b29cca7f080f04c785cdcb4121f770f0782b94148a53f2b09fc20042f7a6a3f3d1f8f5ac19320a990f8083744110a0cf6bd1fc317c14da509eb51fc214c6abe2f57063182d4c9b3635cebe1fc20042f7a441f31ef93f7c19320a9937ef9a0fc14da0d0eb41fc214c61ae166b04d98212c11360b5304d194d7adfbf166d0f0753f7e8fbe67df3c4f55f7ee0b64284b3efc29b418bd47dfa6ef859b43f3e0c9d25efd92b4b63e530511e358f7e8abe17cd2faf9d77c2e6a4ddf864e9fd7aebbf0801042983274c95a7f5f05af87d7c1a0208812e8f87d8c11c609a311e387e7ca9be0bb706b28bd5c16a6089b04d9859cc11e615f30435859ac177a0dbd32429a8c4145a1e310f705537e15ca1f9d063a9916c171a3bd13ff49246c2e8e0d1911595037e14760cc8bfafde2b485095f5f840085ef419320a99064e98d7c61ae23c7292b859ac1366084b29afd4b3419ed635f9e07859ac3cd6380f04d982ecc113609eb3a798788a8abf08010bde95a7c11320a99040782a3c131e0a7d068783274fb3e094339cf92e7c2e6e5f9f0f07831d4c4be1631291482914cb75625fbc1698e749f3e0bbcae2fdce6c3d1a1df505fa8d214498e1f790591831ec8976085b046885d6c130e0bcd0bb682082bf3f579337cfd6e6c9f3f166b04b5826cc3f66089b04b985a2c163645cca5cfc2b94873d739f86d2835942e6e439f8fce9767afb3f5cf736cf5767ec8b65eacb6cfc783c18ea459f064e9067ccf01459f86d2835942cca17370b7b9fbec3de27b1f3ff45067ea1ee70f73377948a4148a672932dd55a7e159217bd2c4f9e27c18fa509f04ce83594ba3e50f72e0f82ef41b7a70c10fd4826cc2be6091b209883122f13f705b3c8d5627ee63e509f064e96c7ce361509f8b9a82d7c3ebe0c5f05db82b943f3a645b2f569ffa492367b1f868c944cab63f5d1f358fcb7847d0673dab98fc26741aca711f2e8f9973cec595d1f840085ef42e6a1f35045a832d4156a0b5f0faf834041102641eb88fc2b242f7a6f333839831f4b83e0bbd06de9c304bb0209b31423857cc2c36091b057487da43f2616d5062487d142fc55c1f86b592f3410e67cf72a0fc306c3ec5641f84a194c4a883f09ad06d682eb43f5a6fef0b9a82d7c3ebe1f9f2a778317abfdf55b53f035bfbef32662ef33778291487de79ef0572831dc10ee0d772c069b41cce5255b4a1f7c30043f7a16b50f5a85edc10be0a5f0fce9faec2d1979ef8fde8314c908e15e30ef1835dc147e0b3f2f3e85c649a6a7242a777c200417ba1e133b8459bbe101e098f0b9b8783c1a1e4aefb39482b94148a7e06b177c26741aca68ef04078263c3c1e0d0f2a77d9ca4148a7e073c77db41cb01a55b4b477c2b24958e65cf24979c91c9ade1ec929b792dbadedf0801068d87c6c17660a730f7987fcc18926335052452dbebb9e4aaf0b6a54dbe187a41af283791a4c136609132075535be159208530b94931bca0de0995048985b543c2a0c69048a9a7ecd5f61ebd04d9834cc2ee61f0b04c58212c2ed646fb047c8b784b3ea0c09322382c6c12721fb3040d9b1bef59e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6d31f9730463f7a0c530aed8776c17b6179b042d8296c1a7608470bad82aec3c8e17c70f1d82084199217490672a00441ada1eed05768780c2fa60c12c008c5b242e1248c704d491f843f9defe1dbb0a3b84167e0c750600acf84170216f17df0b6f842d1af76130017ef86e93a0a353cd976f863f7a0843192a8300c2ffa6643051a9500b67c31ded2b70830bd07c2168d7bb08fa6b07c30c0160f085e6c173608470ba3879041ada0da10f50b67842e92163b049d8216c3cb61e4704438271cb645d9e18f3887bc419e2096f0fcc858542daa0a9515ed85abc14668bc15c50707863f7a0a3b058397d24108641430fb2857bd178216aec770c3004159216c90fde877b418ea56e147b085a34b8621df505faaa3843c820b9b062d8596c9a6a179b052d8796c146a15db051d8591c56f6173b0523833243efa1ffd06b6879c43de20cf10676826a43eba0b69041885ca411620d910534824543c2a1eced470c7ef43ca216f15fb08c954180676fd332185d6c146a085b0eed8c6037ec31fbd043187df4a50209c3277e8791b1ec37ebb7bb0c28d4c8b5b76186bb831dc180216c9063aa62857b82bea10aea87f54188a0ab7065ba2f043d6ee0617130879c592c2179b05cd834ec2d7608470613879041ada0bf50fe89fd842e0e1f07042d8296c3fb61e4705ed822c41aa20bf104d482a24a74e0add0ff1833b392c30c01056485b243f7a15db05838591cd736168d0efa82fd456f61e410ffe8316c2cb60a5b0f2d85cec148e0d6d067687d742dba1ebd04d485f7410621729045882454fbe5aa6184858342d14c309b305d985dac11360d1b34bd789861802b4610bcd82c1c2c8e6b9b0b46877d417ea2b7b0f2096a9c9b9a165ada30c300417360d3b05c38211c3c820d6d05fa9fd842e0e1f07042d8296c3c8e0bdb057696e4c3eba15dd0f5e7818618021fbd05c0879454742179b05dd833ec17f608470ba3bd6841adab3a104a2877c597420bfd0efa9fd842e0e085b0bad8791c10421ec50f7672e862db2081333998208367431fbd045282a942c860cb8d1d0c7ef42bb60b070f43822c4d736168d0456877d475868da18bfe8c953eb430ac9041d8211c2e8e0d8906b682da4106217290458824543bb60bdb0b6a8216c14b60b950f2387c1c3d8e5b2350d0c79c43be216b77f50c7e657141bea1860082b242d921fbd3f5d942a49a6a31813a4e85a342bb61ddb0efa82fd42f36085b05fe8790410760d3b0bad8300c2ffa1e5104109f26470461e710f34877c43eba0add045685cb4135216b70f5e9154c94920b6905ee85e242e5208250f0aae2843f325181065b6e28610a6694905a966286180216c90fde8314c146a1e3504ea85f54fd7650a9269a8c604e93a168d0aed8776c17b61df505fa85e6c10b60a5b05fe87904184e0d270bad8249c3ff60c030bfe87ff4d4921e5104109f264704609d30f34877c4115a1f2d0b9682acc2dca0b2525246f4865cfe08310fe8885f4e33a237ee690c30043f7abe210f2082fd43fa2e1210bcd8336c2e8e8921051a9d64cfd7672a70b468200c17f989218464824ec3cb60887611083633c24315db051d8c604146a08c8ff10c34e457bdbe2185cd934d42f360a35107a6b88618021fbd0ba4828ec2c761e3b049d85e6c10b60a5b0f2d82e6c2e8e175b05ed8221c63023d97051ab08843bea0bf505fe879043ca276fce110c30043f7a168d0401859d417fa1e41062187f4441798c21860085b24148208710638859c4166e0c9704eb8775c2e321749051d858ec1276179b042d8796c2e8e1e4704438271c8e45a021862296b4b80430bad0bc28230c890a36db12b58f46cbbe5afc18b64857543faa0a352ca389afc1476163b0f1d85e6c10b60a5b069d82aec17b6646304d4b2f061aa27be0c5e0d914cb465f3c1992a8790418066642c9e0c79041736179b051d83324c39608c8dee0c30042d9240e1058385c1c3e0e7ebb0bcd8216c14b609350aea87f5417360d3b055d82f6cab25d9c1860085b243d72c0410520826c410e20c710538859c4114e1e970bab82b5c106e1637069b82cdd9d827e4704eb73b06141acd410fcb82e14193af0414660836941aca08650b328325c12ae16574c2087e743bae2457063a828ec2c76179b042d82fec2e8e1e471de887bb4ace677d1040985754acf20aa4c660d973c925e724771a0bfd04192e98410fce8775c48ae0c75051d858ec1276179b042d8796c2e8e1e4704438ef44cd920b8d0fae826b41779ff418b18a6105b682af40cfa0c25b5de834eef05a96bd078e82091520578919c96de080926498784cdede59f4e3a0c5b5418aefb4185ca9e9eb7683171330e776d062c2a4ffb062b7ad07da820ac8d5a0c2ecc10e61e2b0fd582eac12da4eef1fbf78d0615920ae5047285d94192e165704ab935edda8356d32d1a85ca39a83084574a08369415ca08e50bb28325c2cae0957050c826749af698410b18a8e03d283d141064ebc10530821dd7063abf903a2830d650b328325c2cae1f9d058a9e743fc83aa4104a18b7841a861f6b0475833ac17661fb30439878ac3f560a9b05d5825b5b4820c970fce9df43b4836f9306d6ba9069dde7a7ad520f61043f5aac411de885d1c2f3615db0f7d880d4106a171927188325c18ae165706c2b91035883d04134b68595c18ae1f9d06c28325dc883724727fdb110615921e150b9482024e2f5d841ae4590a1330830bad358f9722ce361c841b8d89973ce7b5f041866a9c91c7285d04184ac82c54138a20d70fbc701071c02098506c282e143f0a0ad504aa85d5411aacd8104d6836b4175a17ad0457a1e034f035c5f39cd970c30f03ab810fe7878bc1a5e082f39df830bb57030caf41c085ebc155e16af6cc09511c966678eed1c0c582492f63f4ec1c0c7ef418a617c30fe18208c107e3123049f73606175e85810b9a85b9c19ae080f060f8257d8b030c9d6d406160735020a0d064ea6603b30316352a05666063e5e91810b878dd842cd609b30bb58b784b9159181d0c08215df501) (ReplayFast.packedGroup 6 0x179b042d8296c2bb617bb0bfd82bec6302a02159d0832dc128a09150ef885b54172a9fd0fc78c2b242e5217dd0f5e91a4c3f66726b058d90333e1e30c01051a878d413aa17d50fce85edc1aee08773f5d942a49a6a31810aed8776c17b6179b042d8296c19b6083b069d85aec19f60bfb05c382d1c184e175b04fd8261c124e1ffb6138879043fa20bf56cb8afac42f421f9305f1b55c41aa21fbd063a85b743d1a0bcd39538b613aae316c90fde826a4a74e6a49063a82ff418861e8cecb8c5b2522e20b5106a8832dc13520a89055ba2f043d6d9171856485b241a7a0d9d063a87a354ce20a8904d4836a42dba1729693885f743d5a1ebd049e828cce4d5a6718b6487ef42dca0d4505c4877a4ed4e1ead05feb49c418061ffd0bb685f13a4e31fbd0f4682f342f062d84e138c300417021e510b3aa6ec5b762082505b282c942d6ea071041085b243f7a0d9d06c4820c43bd2a87105feb61c63bea1e8d0bc187ab350e31fbd06018580c3c066a490f46827343e5a5ee0d038c2b242d921e7106ce85db41b120bcd05b4877a42e521e150b6ab1ec4196e1f995c5082e54156dc7b18fde8314c2e460b233fe676ec61b3a1788cdd8f36c597621df10b7272ec616ca09450b6487ef411da176d04f887b341352083129d385fa4d492172d05feb46c43d19cdb18b6487ef41042e1b105b28251513621e8d0efa82ff42c061e033e4c9ecccd49216dd29d3826a313631fbd3b7e8c955a3630c430fc182693c3631eb70b7283364196e8bc1055b6fac618021e41061087f4417eac53105ec9d733ed6316c970409f91c3f6e0cdf06a785e7c3bbe17190bc28230c12ca667332e7924bce48e09ad06d682b7d6862e8b1051a85f543eca0ce506a48c604bef21eef0b378776c10b60abb4c58826a416d23b210b89878542f2616d5048d82654470d98b186a896783d1630c01056485b2552624d3518c097de43c8215db0eed82f6c2fb61fd10bcd8216c14b61e5b0b5d8309c15761e3b0b03a2cc416921f09068487bbc13520da906a885b7480f27f050b9495d1c3f9d8b318b64825243eda1ef10bb6833c42cde09a905b494e9c76421e150b6a82a552a627c99065782d442d2a92310fe7654c618a6083306e982cd38a630801048d85c6c136608730f5987a2c6e69a9318aea87f54188a8ed1065787f3c3dde0ac90b64a48c534620d51381182d241476179b069d91584135215dd05b487af476420c695318c5b54172a248704d98246c91661792cd18c300578620b49381187c242dba1e412c42835a324631e710f78859bc2c2a1f993a86ae28378630c01051d878ec2f360a5b05cd82f6c85fa1e40da18c30042d920b8104a087945ada20b9d05ba85bc56ba215d50622a3b44195e1fcf0f77a77441b5209150b6a82e553fa209a9041882c24fcfa08b0cfe8c7ef41a760b3b0b9d85e6c10b60a5b05ad826ec2f7617fb057d8231c1042179969e885b6417fa0d0311e68b57de7a30c8b296387a2ba7a31fbd04298820c128a0b7d065c832941426ddd1b27685e4b3ba30ac90b9485f741b2a771316df9aacb6ba316c90fde8314c10c61eb10aed8776c17b6179b042d8296c1a7608470bad82aec3c8e0dc70f1d835b575a2082105a487bbc161209a9203c85b74853209ed0b0194e8b1da30c450657a2f043f9dd6d1851a87d943d621eef0eed8216c2eb6bad18b8985e4c1236171b04d9821cc3d661e8b2afe6cb47d9a2667304c285e14b1660b9705a79722c12861f4329a48353bd9a30c010fde826b41b5a17ad0fd6b9544129e0ccf0b6782e5c1a9e08b705a785d3c2e32875105c0859d43ca2c751051a82754c00650a918c08c0843bea0bfd0aed8776c180617fd0bcd8216c7046175b045685cb410421e490fb8929238ea34fa33b8161d461802cd2169a88369410ca166506278213ce0461f0904788e5dba6a30c01063aa3d84cdc27f612c5985e3c17ea492f0f20934d43faa0a353565be844dc660c4f24b18213bcaa30c010b6487ef42f0a08c304b29973c925e72473cc9a308554c29a510b5a87ad41b6a08fd0b7e8297c10be179f0bdb922142d1a2b7b0b8c8221cfd76179b0f2d828d41a76093b31f9822bc135208c945e082c242ddd9a518600a9a4417be0cdf051f821dc2e32f79105c085bc412eafbe16428a1144146a645b066485a341476163b0afa877d42f36085b192a8211c3c8e0d6d2d53611463d62af910528827bce4521f652ad19e40b90a315db0eed82f6c2f36085b052d8211c3c8e1e3b0f8387b1caa0617490b4685c741ad9af918f5882abc2ca28b90fbc8c3005b32272fd46c887d9413def3910f2082e6c2f3615db0b58820c4155e5d0545c8e2f04105df3918fde82fd43fa216b10aed82f6c2f360a5b054387c1c109a168d3681879d42f063254c6c8c30043f7a38c10f2087f444582333d0bcd85e0c150e084d368176646180215d5051a83114c8b60aaf041798bf5178209ef60c882fd52781c191860087ef42d1a1e75192a8310c3f0696910f2082e6cbaca179b0f789037b2d231fd10f84882f34d231fbd6448824d42e320b19048c8a48c3f6e0d77063b9c8a41a760b3b2854934d42f36085b1ecb8576c3d0e178772489fd8414ea167505fe90c142f061fd10556833341961e491860087ef43bea0bf5192a8790442fa17fd1d61822b41961c89184008300410a6efe10eef87edc15beaa115588828d43eca4d350f7787904184217130bc98246c2e3609b3043987acc2c560dab0bd58226c3d160d8104b68af7c1472ef40d588c30042d92831118c0934d4bef20bdb0f208296c3c764fe0c188c3004159216c9042987f54188a0caf0fe7a2f043ddefa110f2087f443e12e121046485e6c3c760d3b0b5d8296c17b608b106a89c58c135215dd05b487af42e520c690b6a82e5416a62487054d85a6c13661fb304398322c2f160d4b048d85ecc3c960b8b3f299882c3f25fa1185cdaf8842f367023065db2f03542316c90f2885bc416eacc11045887ac410620a3557e0833241476179b069d8211c1352)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e3f0bf8ab883df5308010bdeba8a42e6a097d05738235c15ae0b5f0faf8340411020c7d0f2785e14118609655ed482e7c2f5a169d25a6824ac165609b30fd98202c12d6394338606f6a6141a0c9d4cd487e7c175ad9a9297b8214c10320c191ca18b89c680277cd04d9968dc12365728ecd4d0b4c97bd99a98526abaa410320c19050c8e50c68020bb704d9859b4123617936f548317c1b5a2f56ef54c31d5fc52171305776baa618ead6a9062f821b42c62b4a8eb54c2b2410a60dad3256b18a43ec608e305a982e8cb7c2089b0b4d826cc10e6178b06a5821ac2cd6091b05c5836f4177a1f93067c9366cb2361fa904349882c3bf217452db16d2a610a617cd7d14a12a415de17136ee8612a6104afe2905dbb64a41592085305a98226c19360a9b0b4d826cc17661fb30439857cc1a9609cb0435859ac123677130fb98312c3d961e4b05c587af41b7a17930fc987b241b520dd10f229646c3f52604905099882c2daa08c504dc96d8c3f2a179905e7823e4188a0b51366982a14194685291ed39474c800a15db057c85e6c100a0c270693830d4f2f98529841a8a48c63920804ec94c214c16a62467044d826cc2be6091b0bc987e4c2fda620b06b8a4d23825354ed0fc9604a6a9da1792ff14c30043f7a17190fb287e74a8b6645b0b46af48410860bf50feaaa385f4221e40e314c36b4134654acfd14c784c17ba5fb1363885e4bd45308010bdebb0a411320c9905bb85e141186096522d98322c3d1609b3043985c6c193ad448f614c20041592cec90b8882244114e16e70f0b82c5c2c020b0106e485e9ce3ee1785046182594141a8fc9064e92b1ccce60a190b0c85b8561921f635fe491ac410a5bfc98429858cc2f26091b04d985dacc0158fc984d6836b4175a1fe705f3b37243fd20a190faa82af4154ee489060087ef418ea1f9d47b095b84b8627f6104338210c17ea1df9547087e643c821e67269a833955b931fd53c5a7372618021fbd064e831d5bd927a7b055385c643f3a8f612b70970c4fec20867042182fd551c21e41269a87f54146afa113c5a8299c1ace64530f337fb263d460839054277b263c260bdd0bc98ca0c8d25cec9840082b25c69209b106d882ec43f620cd7051b824dc3c02170106cb94edc2f0a08c304b282834193a65cf2563935ed269208975fa4858642dc2b0c95c64989c5d19215d70fce859b418ea49734c64836b43e7a0bd7060ea3d843eea7f60dc64c5ead62921faacc64d31c4e9e5e8c985d687d8ce3963f7f20e49072b619317bd040d87ecc2d160b1b053c85e4c1306307edfa4d99cc135a0dad05d682f5c2bae17190600831d43f3a497347b098bf42d1a0bf50efaaa3843c824d350fea828d5f42278b5042b8795cc8a60a56c9a4c28641891e349be53b1e24133a0d650b18a95253a91dd49fc24be3c33a937e4706a78230c2f0a9f893923935ec3f660a9b782499e4b4a930a0d73c4999cccb9e492f25639c91dc9120dad05d6935edef12c148d8a4c26cc1766091b0fb58326cd2f5c149fc7882b243d92f8497b248226c1366091b0bc98784cf4f5f6498429a512558925bb104298262c2d96162b06d585eac12dab24965249d5c43d79ca4992439b1e4d8de4eeed924c20055f120915067c85b5490161ee1050482484c4e2161d0b8987e53589317eb040d826cc3f660b1b6a24d2bc42f2594498400859244e4609714224fc1241b01f8498400a7e243f660a9b6024bc125df12209b26247c1263d660c7304d9829cc12360aeb34bd701262be61ff304d9829cc2ed6597acfc4c5ecc8f29ef89853089c8b5f13f8f1048abed042da9f78996f08350c3ed6ab41067579e261b0a17850fc771e26193a98415968858c5e7120b97064b85e1487a61f9d04eb7ce27ed620a0d71c482594d361e3898564a4a257912e28933399e64ccb9e492f392387754106a1635049a85c64163209191491826b41b5a08b70bdb835dc18ee08773914834ec1676173b2854934d42f36085b052d8576c187617bb0bfd82bec1b3a0c757c7887b25bbe2c68905a8885f4196e0c21048ab22242da9c689860087ef419621fd10f20969ed674209450ef8b2e8417fa1df5279987a33251308c334d878a277912667304d6836b5b9126286de44c5e14d361dc89bcc99973c925e724734d8bc3c43f3a17b706bbb122410ede4898bc5a29843f15c489e5f8b2025ee120b51065bbe3c4122ae0890b6a72226156e0b951fbf820e41a26c5310bc978226156e0b951fbf820e43d460d130bc98246d8a6209b30f7a85bac1705f7098b64bac2410621fd106ce83625f1e20c3b06d4887db761308390f5189c0cbfa5eb0984588576c3bb60bdb0bed85e6c10b60a5b0f2d82e6c10760d3b05dd833ec17f60b87042385d1c184e175b06dd8201c130e1e470f838581da2121eb70bde836742f121713061085e4c1236c53104d9828e45e91d109860082b242d921fbd0412aa02413520b690ef487a241512172906b68790418ea9a0905febe824196e5afd059185db41799fa098b7c82455d41216d4cd04f61c43f79ea098fde82df544121fd5055b82e554342082165d0b4f4344130c537a04879c42eda1df105e685add2a621f9904e9828cd7141f4098fde8314c10421e030b6c827b4128a0add04e98325419720b3504598329350130da97c78720262d920c53054a87b542baa0bd50af485b54a3a631810aed8776c2fb6179b042d8796c10760d3b061382aec3ef6160704d48354557e20c553de98274c196e09dd0b0a9766b57e31ded05c472fc7c7e20b51065b82addf1e20915531878fc615920c757c7887b241b52d9f16ef8c7adc2e261793048d85c6c136608730bb98262c10961e8b055ba2f042d2a17d9047c9634bb3e316c948f882a542baa08550b6a826a4122a4005065b647c743e21fd14578687c62d921fbd04588576c3bb60bdb0bcd8216c14b60d3b0b5d82fec2e8e0c2725248261c3e0e09a929d382b743d9a0bcd0b968248c3d1a4f3305fe62bc62d920831055b826a4860a0d3b059d85cec1282) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a90f5e820c410aa60d8fc9cc25941186c638ec9cc5d9c1aae081f0b4f8293c2f0adc39136b6c4e62e8631830bb587dac19d60aeb04d982ecc10e60a730af9878ac3f560bab0639bbe2413ea096d104d96f8cfe761648e31cdf6e410f18639bc299cdf3f4730a0b248e8850bb4730853691c87dac11d60bb30fd98312c1536bfd8e91cc214c6306943905ca82d4c7efe0c9b1f72bfb23b87309cb05e5826cc3f66176b18c1a7e23e8730b8d06c6829d4bdf594398bdeaec241af9a43984298e78c159208530f0a82d4c2e520c3d23496a0e610a616150fcc8a5dc2daa1df905a99a8c42e661ebce01cfa2643d7a3e8318c16ff6652ce0b52efecc588c6abd9fd98b648314d4d320c5d06ae82d742eba0a170feb830dc3e1e089f0f2f8357c3e7e0abf0b5f85d4d05b28ad90467b4b64193af041776c82b9543b2d4d904328599417de0b6f5ceca61043de21fdf2142831d412862de1389e9c224126a1ddd2b5d970c43c7db9d984d6836b4175a1e3f0fef829142e3239717e6c87ac4830a1e51361168766130a0b850b1785c6472e220354c2087f7bddb3167706b2b5364170a162f4c2087f7c16a2166d063a87b343d0e09870bcd8216c173617470b838ef447b2d8ad98bc28230c12caf058e96cc7e742cee0d656a6c83614135d82d9bf2387b7bf9b30c01043d829ec2f360a5b05cd82f6c2d621eb10fe89e8a3a9b3cb5904a18230c5bc20d430fa18233c3ed608eb067587b7c17661fb30439878ac3f560a9b05d5afd643e3a6f9306d6a7d0410a5bf598fde8218c193a6f9304d6836b4175a1e3f0fef8291418ea5ead58ac85c1c10b609870f238371c2d9a0ced05018228b96b3f0590467b7964193af04137999973c958e72477244935ec925ec4592a4287f7c135a0dad0bd687eb43c7e1edf0522831d562b2162f64ac859dc15ca17193cb19b08c2de2713ce4acc2b25f1e21ec940ac6c56616a2710b0f66858d43d0e31b153c060566122aaf89412c85b53bcb30ac90f8ebc104de6665cf25639c91dc9124d7b2497952143fbe09ad06d685eb43f5a1e3f0f6f82915ef320c757c7887b25f0b2162f048aabe242daac459412cf71643f2aeb415da07716610a60bdd049987af42f266049048d826cc13160dab0bd5825b56491c4598b65ac5243d95f85985a89c42c3d9a16350f438c6c4b8bdc8598665a29841595f0598f5c83275e0826f3332e79c91c9af6492f21e9999cc3fbe1edf04d6836b56f32dd497bccc7e742cedb7998fdeb76653f121fb3054dbc12441361649063a879c415da16470f238251c2f36085b052d82e6c2e8e170706c385a347b2e16cd0421a3683bb331fbd0431859dc2e32710b063ab46643d7a0bdd609482f8c19da16470f238251c2f36085b052d82e6c2e8e170706c382f1ce2463d96e8ccc2b2418ea710b0b17be3c418d21fa90b6aaba642e26099540946ba6617de1f65389e87bc416de1f995c5082e54135da69985648214db382cfe9052e8597412ba0d53060b85f5c106e170f0b2f8257c2e7e08bf065f85f2414521f4f32fb85e14118609650506a2264135a0bad0bef83275d1320a77404c835543d7a166b04d985dad22329d18f44cc28653f1224830f5e6226761329099053b6c2661432099d3339642663f12809906aa83274cce580998b1885c6546320a350672835bc193a1f9d6b8c85f7c175a487eeb8cc30043f7a0a4d0b369c47418ea66e1051785854afa616bd06d6858fcfd764d353fb08210c17eaa8e10f2068c6702321f9d223f859b4193ac5194e8cc77bc2f7a0c757f14858fc1b5a16bd06b5835f410e616a32a0f71467223217bd063a98984145e0d7d0589828e489f617930fcc85c6cb3120878c88cc7af412d61fb3058d8d0630233176b0fb5823ac19d60aeb04d982ecc3f660873053982dcc1916178b06a5820ac1556166b048d87d2c14160d8b04a5831cd64321f55064e87af36433d8190f2285914aaf27e53110083115e832ec190befabfa56831ec19840082eb4169a1f410fda7d0667e4e0800da0cc59b4406a44031c608576c17b6179b052d834eda2d1d819a23f859b53fd21def0fceb0064fca622010622af4842c7e0dad2008700661adedfe906d6832742d79dfe9c8b4858fb3fd37b530bec87abb5fd31f1d1a0c73fa610020ac90429a85a413ca15e50ef282f942ece0d570bab877dc103e0c1f054f85a7c3d3e0c290b298293d3e021785046182594141a405504dba83a42e32d0e9068f82eb43f3adae90b8f8d57c5c6a3cfd0b118273c188a8ee90bb587dad99d209b305d98940c2e160c8b0bf58586c1236088b068187d8c1746aee904779ff54168a3ddf0500bf8835dd3e369064e8b2131dd317bd06be8edc41a06081b128187ecc3eca168b0477828e4f6a5dae98be6829b5b1d2176b0fb582bac13660bb305398322c2fd61f73062582fac18e635410fb18273c188ad4e96674c7d9419ca08ef71b4821bba9d3080112818d5ac1a068d910bd182504487e58d2ec74c5ef47d5e17bd0fb28339411de086f7cb489823a1d3d5690b36b03a42e3da0e98fd69e25381d3171976b4828d42faa1f650672942a4630208ef04378776c10b61f7b71b4a2da412360d1b0b8d826cc176608730ba587e2c3d16f3692abc62da6193a570af9b4c95b4901609cf05a89774bc6d308010bb587dac13660bb306458352c3e962a6ef6b4c7ef43f3a545b322d831d4a7422502eab4c36b4bf66176b04d985fac71e21f62fcb4c20042fd61feb040d826cc17661fb30ba582d2c2d162a6ee8b4c78ec417d9169d6e4af483c2d350532656685a6159217bd0429bbea42cfa1e7d067182b8c2dc61ee304f18345c3c6e0d37046f87afc10fa0acf0bc28230c12ca0d93048d8346c16361f1b04d982ecc3f660a730f598202c2e96162b0bd582d2c3fe6394323c997ae4141a09ad06d682eb41a7e0c3f423487b242fba0c9d2349611a610023f214c3483274ee1198698b9ea21a412ee0c756834621a64136ef893d9d85923a0d317190fce95b85fc52092f0ff7824546e7e) (ReplayFast.packedGroup 6 0x15f7042a9c54bc68b737d05d6bbe13868b0ac90fd09c94c890a1f3705d682674e48e4d7b0524be124cda61728eaa2fb9158042090f0b3682d45728aef850f9b6e5162d921f890b8c94b4c406a0af705878576c4b0a8f85064e85e6c3e520a150f6a924bce2a616d50b4a857dbdc8b1f1d3799bbe143f3a1f36fb22c3694146a16350beab16143f5a09ad06d682eb4161e090f702287e84e4a61f374a22823dc15ee72d306d482b241186099d3923b21649af6492f4fc485ca42c921fb306ca82a6c2daaa4393542651161186099d3923b9224cb9e492f4fc487ecc1b160a6b054dabe2419f2a8390f7b82d95768215f6f022e3e1411ee08c377c287cdc3eca15f745e082bdbdf0b099d39239973dba918f858b649cb4c3e5246d2ebc2c7ae50b0a0a0d69c28369415ca08e50bb2bbde43e6e1ef70afbbe9e42c624d7b05d6a8e03a70b16c913cb829141af2087b053d85e6c14b60d3b05ed8a48d8b0a09ad06d682eb42d620b0f0487820c4ff4609a8e2c2c3275f4f18585d0dc8583bf30b0d850bc28235415ee166764c26a616fc8e1de6e4c2e7f643f4297f8f8c2c5b74fe09b1858bcf85eb552f19185bf238247bc30b0c010b8c8cec3830b1ea70efba5ae3fd0b16c90f5cbba142d529fd8f742c5b2418a69fd90f7285f943fca0c150fb382d5c17ee0a1f064f87d4c19a6eb0504d6836b4175a17ad0fd687c7c163e091f0522b0a15450b0d850b9770a1610c60d3d697cbe2151cf21f072b5d9bd25fcf20a5b331d924bc140e1f2704ce85acc1b6e1719059a7e21610c60d3d697c8250c77a21747066385e6c1ab615db0bbd8301c160e172704ad85acc166a171906db826741aca72472563b92249af6c45924979973c18020c750b4682fd592b21e4106e783564b451eb05864eaac178b0257dee582c2005fa0a0a8105888579d460a1785618268c17060ac305cf9c85e9b060b1eb933397f4172a0a1eb90bc2aa5e4cce6ad05e97c87b9c11ae0ad70f2f87d7df7719505fc8287b9c11ae1e5f74dc8793bf20ba90562c08329c1b2e9f390f6b6a41752f2f60558828329cafbdb105840082b25a5f28e057b3c826c41b620bb10feb824dc112e47db06d2935ed26918e0586cbb9ee3ec0b1de70f6ba81e3ac0b0a0d4d026581614320ad5055385edc2e6e09b7053b87cddb6f19a05e40282275f80ac2056802822dc3c9e0b7706cb85e9c149ec078e102c7c64181ea1b8fe02c5e15e80a1f1904d385a5c2fee0c0f70b487cdbe80bd405040fad6e3a80b08010bdeb1ee411320c990f538369c152e1e970efb8203d500b1f0f47bc720162e1e165f2ec4a7de414edd005844ea8014103e9f00d002c20057ff20c810540a86e37ff3d2f94b5ca86e42e6a1ee7046b82b5c3cbe1f5f6f5cbdde32ff3f2f9050685eb517f2c3f90f8c8269c2d2e17f706078223c1b1ec580c5fcc7b943ece0b5705fb8287c193e099f62c070fe78df2161174fca77e4157ee1f8cefcf97e42e6a16e7066b8203c183e095f0bdb87a7500f1e5f9f0fc83174142e1fd70f878227c3cbe91f90b3b7a7e616220ca706d38239c3dce16170b8bb160323f31e9d5fdc787e62f7a08536c40a9be5edf20ae30b718254c1a2e1e3704bba3be6cfea0b92fb7cdc7dcd3eec0814f80a5ae5d371a6f9845f997db8df31e4f05bb8365c2f4e1f4f0fd382b3c119e0a4f044eb56e3e5f31f8f0488832bba5f31fbd0629827f42bfa17c30fe18208c184616d30f698785c122e0a370b1b82a3c153e0b5f0b9f87afc2efa90f904d6836b4175a17ad1165824fc107e09df04c285e14624609110667643e78b02db7950dc8277d3fb257df04ce878443ced9f798f4eb5ee3def30ae504ce87cdb9ef31fb335f663de614faa2b8fbbce9de52ef2db797ddc65de62f5a9f3905cf69de70ef2099d05db61de73fb2169d068882e7bb6f30801040c83064143283790f738235c143e0d01044082edd3fb21fa111b060de7eaf2dd7905aba75e3baf3ed794ebcfe8e47285ed7986538225d3fb21e1129db7d5e672f609b1065382d5c3fae0a37049b8365c112e0ae52f2390edb32f316a73824a7f6352f3173504f38335c2c3e789f050c8e50c2f6efa3904a7858453fb1fe79b7a49ce6cad76172f06778373d9cf349630637639e610daf438fb3ce7f65ccf209d70bcfbdee3ccf30d11433cb46e52f718679e8dc85a9bf4f30c010fde87a6413320ba704cb87fdc191ea8793339a86e42c1e0a4568dc87cdc15ca171906bc821ec14f6167b0bcd8296c3cb60d3b05ed824ed48f21f9d13a0691e62cda0a6d048794244161e30d76fec9e8b415eda8798fd0b81e42eeee169355a87cdc3c22160ef03ce86e44f2da07984ebbdee380f348356bdc601e6129e95b918a36fee7cf7297b921a68598daf7232470488bdee613be1ddf53dc75ee6141a656acbdcc59ddd371e7b98467b56e34f731edf7ddc71ee6141a0cc332b57eee6100217bd74dcb56e41a020881063e8793c2f0ab5b905cf825941186bda90fd0af6e43c220bb6dedcc214c869a67f50bc9858cc16a6089b3a4587a6b6b73beb90429756e74b7295b985069ae24cad5a5b9b33985e141a9eec296c2087e84ef264848f4dcc7ae5bd72a69960dca86e4788ed1b986b29cdf59082779ad0dcc2834fc8dc1b9ac788283481c658cedf5cd038cb96ddeb9846aa9a643f428eb97b5cb61031d73091174407dae63e86166321a68f11b2d7308010bde87c6411320c9906d382a5c3d2e0bf7040787c3c14faa2b90bc282ddc193a9fd90fd0ad2e345730c9d779ca7f643f4265892c1a83594d21e625f37cf8f21c504e70c0da5cc214c1b0a08d532c499fd412225835394290d34141e1633485c836f4be16089b2d1b826ccaa1a4d9ac85cc59ac12d609b30fd98202c16565074df9cc5eb4141e9f398488a7f63de731eb90bc2be4e41b5a17ad06878283d3fb21fa10f088dd3c2e6e1f9b062d8799410b60a5b328687aec2e760c8b0b4587a2c524609b30fd9821cc1016096b0bf9829242fe20ac90b6485824101209f70b94836a4c092))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa7050cb62563ccadac4cc4ac779c2f5adb79355a931f53409f095c84aaa614141aa094c84ac2864b48e8378d04af94543f120d6504ceb2c15014a09ad06d682eb4102e17e7768aa5c5411869514cb8ac7ef5a5f21fa70522832c42bb61ddb05ed85e6c10b60a5b05dd85d1c130e0a7b0f83831d43d1a09cd0efa82ff42c061f7905bc85d942d71ed15e97c8250d2a2a1fa705228ef445a0a0cb0ca8ac826d4589e515e97c85a9c2e32a61504a1be054135a0dad05d6822c4102e17e70aed8776c17b6179b042d8296c170e174704c387c1c77a2ae150fcebd8535c2b1fbd697c87c34c545f6158fdeb4be42d1a09cd0efaa36834c2bd2f9460a87e9c148a0ae53ede8576c3bb60bdb1a4085e6c10b60a5b05c385d1c130e0a7b0bbc9e27c3f7ad2f904d6836b4175a0817740a85f9b182b08c304b2b60542cda08b105ed8296c3e0e49b12fa47e056afbe1f1d3eb9760562fce0bad300e7a057e02a0bfd0efa8290c1559f0158fde829d42c0609ccc80ae87142f7a085378f2859f43cfa0ae30b7187b8c3ca60953068b878dc1a6e0abf74f2858c587ca0a19066a8e50c12ee080b0505826cc3f6617b34fec87e85abca55890f088577c2f5a089d266a70f978bca0d3f6632830fc175a5eb94fec87e85abca1f895fd2aba951df1d5e584bb956243c220cc30aef717961b5a5eb914078577d3e7208c305677a7961b0a1785056a823559309f1e5f9b2ab19521ca0dad05d685eb43f5a94e56372a23959dca8ee50febb5b942cedcee58baba93931dcb96e504d88325dadcb0a196d7265b97f1cadae5050cb63938dcb08a7050b87f9d18ca0be6ed72e7f643f4292e5061b8797c2cee8ce506b2b6b14119d92e5de7282b5c176e1f9f062f835956f49bce5f7d2ab395b58a0c976c726b397e9ca32474672c2445d1c9f4e58ba782d3c172e8c64ca72c7a5c3e1efe64d272c227c2e3e8c65068f7e3962baecc6505eb7639618ee8c65043b7a3963dbe0cdf463282b7b11cb0c5d041b858fd18ca17dec872e5815bf8a87657bb28305c2fae165f0b6f8dd8414ee9f3904b5b3de43e9df76585648214d8eca09e50af28207ca249c765864eb2c130ecb08010bde8226419321ea7054b87a5c3bee170f54027cd963f12b56504d88229c3d2e1757056b820dd58caed650bd6b8b1413aded65edbca7f65560a1e110b4e8275b6acb9fd90fd0be5941b0a1785056a823552ff1f965840085ef55cca0899064c87a9c152e1df70b8787c3c14fafe65515c8206418320cd57ae27f9961b5a0bad0fd68343d98ca1e0ed732e699415ce081f0b2f8797df4ca0dad05d687eb418becc650fcf7e997b6f2ad050b4e8d6fb34cb163175e2878442c229f0138fb9a7dcfc8e82d906a7bbe941186ec6506d682eb415beb7a5066f7b197b6f251fcd632c2b55f309cc658be6a3196149ab7a5066ab11942e1e165f045fbbe9388cbd8650efb8207c2d3eefa4ec32c5ef5a5f2e06504be82b9c11ae175f0fafbdde412ca1e4ef032efe95df4ac1855f9c8259416edbfa5cfec825941aca5588f7d2c25941aca9fd950dc9a3c532f1b7a5c3e2a7f643f42f3250506824443c220c111ba782f8417360c5b0bcd8296c2bb60cbb04dd85dec2e760d7b1491afa953b4a0a77055382edddd499da585648214c133a85a5052e85974182e17d70b878597c117ec0390fa7616961002f7256752832041a2e08010564b4be59d4a1f11044885e9d004a08c379e8859e42f328ca57fe26fa963bee09b704ceb64e3dd4b0c9d67526ba96133a0976e752c20042f7a08534952879f415c616e30f1b82b3c12ee0b9304618246c2e361f1b04d9821cc14e61eb30f4587fccb5b192a5e97ca9295f14a173738248230de7a21679053c85e65a94a0c454652c2d45904a0b1527e875296196e0859501282adb494b08010b40935ecc9e5f8a5ef9282dddcf724d7b2497b9224e48e4ac7622c9973c2c920a495f92bab1592b2178ec052c5ecc4a86f048df92ddeec5bc1df25840085ef51e4a0899064cbbce31e4bb13951627dc96103e175f0f2782edc1186099d756282f3df452248704d98322c12361679267687e64c415f325d37ca0c94103e175f05cf85eb42d3ab5b8c192ee8943d7279890b0887784b69e0b9b0fcd8316db10269f738fba9f153e02dfc574dc85e6c10b60a5b3923935eccb9e492f1e238576c19761ebb0b9d85924149229230f3885fc51c4a0ac905b4820c42e52efc53024b5f131c4b0ac90b64826a442fa0da90b6e85ca41ad29fc5050a85b53744bca25068b8577c159e0cc323c972896d3ee71f753e2a7c05c44a7e4706a77889611866ab5516287edc2e321fe10af095a2417360c5b0bcd8296c2bb60cbb04dd85dec2e760d7b064ebcf442cf20a79756287f3c10b2a025065772097a5f20c111ba782f841736179b0aed9274b404b1fd9041c88f33004b0c457fe2c219db4720a66efe2c5eb5ac099fc586ca832bbdf8b16c906d48245413521fcf0418a6b13af8b16d50f5e82a54c1b1a7c5850785eb5830987c5840c830641432abc5053bbaf17c58aa6f8d5e2f4f14103e169f04dbb8b153e01d3c5fae285ef410a60ae30b718345c3c6e3f210405826cc12369fd906c98230cab11f5c58564a7f643f42f1c50f0885844e3ee69f70b948202c13660c8b3286b6de42f5a0abd31677c7172c0a173705538225c176e5a46d0e2c5cd42dce0cd704078307c12be08df5b628286415aa17b77162ac6136d8bf98558c2a9b15c58a17b6d362c35953fb21fa104888253db58b08c3516266b16188a6880f562c5b25a5f20c4505a89a204bd6a083178c2826a3c58b1e114fec68b161002099d4fc4935ede7a21fb30b248292414f21679054d85b043e428448ea62c5c4c2fb21695156f9abeb898b0c010fde87c643d32099906cc82e64134e0ba70b4b8265c2fee0c0f0647833f43dfad7850bbbbd9150b0a0a0d0461825942c62c34571a287cdc2e3287450fceb0084121e166d5da261d1611ee0c456aa26ed162d920c7515bd85e6c1a766fa304d482bdd1782) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f6705ab82fdc143e0c9f04cfb04d41b6e1e115c9abe4d63e3aab04dc9af6e543dca1f67067382d5c3eae0bf70ffb8287c2c3e0c9f04cf8230cacc5c135edca87b943ece0b5705fb8287c193e099f431c738d7b72a1ee50fb382d5c17ee0a1f064f8267c135a0dad05d687c7c163eccd50b27ac8d43f421e116c4a836db646badd504a182595f5aadb9506db85c64193a1f9d0600b6e543dca1f67067382d5c3eae0bf70ffb8287c2c3e0c9f04cf831d4925e65cf3923be3c5c06a0dcf062282d44da62e0552ffe85bc4eda5e035edca87b943ece0b5705fb8287c193e099f048a85b5577aa0b9b0bcd828ec1992172f0f3887bc517820b957f50831bb77ab0c010fdeb4be5b72a0ce70fab87fdc2c3e0d9f61ea9fd8417ea1df579e070f57b72a08870f2d824ec11920cc940ea85cbb5babdb95636a824d4188a0dcf0b97a1b541b6e09650fceb4be5b72a0ce70fab87fdc2c3e0d9f7a1c9eecc160e08870bcd8796c1736093b0464a07561802db95067387d5c17ee1ff7050f8587c133e1ef10b78831bc3c8264530f84833bb8dab92d5436ac7995f5ab0a9d6dca87b943ece0b5705fb8287c193e099f0461a02952a2992d5edca8339c3eae1ff70b0f836dc2e32e0550bcd82e6c3f3ae184e66af4be5b72a0ce70fab82fdc3fee0a1f0b0f8267c1b3e1eb9052282445fd0a1f1d5daa8250dfeaa0db70b8c88e5c5bc20dcf0b9785dac7b069454ffaaf6e543dca0b5705fb8287c193e099f16f08350c3ed60ceb05d9821cc3c561fab05d5825b5d481bb55e97cb6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e0d9f682aa055477a20ac30ba38231c2f360a5b06b2924bdc9124ac7622c935eccb9e72470aed85dec2e76d95564ac8373bb2ab16c90629b4be5b72a1ea9060a8339c3eae1ff70b0f8367cb452642d1113605562d920c53697cb6e542fca0c15067387d5c3fee161f06cfaa9541b9e269705a89ce6c999a0805065887f44690a1df51e996a957b72a1ee505fb8287c193e099f06b29c91c925ee4892563b11649af665cf6dca87b943ece0b5705fb8287c193e099f64ac65157a5f2db95067387d5c3fee161f06cfbf365c0aa179b05cd85d1c9a925d35673c833bba0abdb950fce836dbc0ab16c906298218c1a7adb950bf287f943ea60cd3060385c9c2d660b34fbcaf6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e9094edcac30043f7ab2950b2087c643d3209a705d385a5c132e17f706078223c191e0d8f05c7ab195898a1fe9050c835543eaa0cd51ca187cdc10160c0b05058582c3c1609b305d987ecc10e60a73064585e2c1a9617eb06cd85ecc3c9608eb05c587a6df52ade950f08a1613bd2b5a477d1c85ddc4286094311678583d0d2a5853053682bdc161e5e9b3b4e61a563e3af040fd4ac2b9419ca2de10bbb87bdde0827e53055e9a5e411edb295860085b25202a0c41058882a442d22099106538369c11ce1ee70b0b85c5c3e2e1f815632bc2543f4298950f08824442d4e) (ReplayFast.packedGroup 3 0xdb955142b6e543dca1f6705ab82fdc3fee0a1f0b0f8327c133e973506d2a4255b72a1ee50fb382d5c17ee0a1f064f8267d230a0a0d525a8593c15ca17650472836dc19de0c6f04ce935ec925e72475582858c4175a0ac96dca87b943ece0b5705fb8287c193e099f62208fd3c2daa0d712b1d692d61186fad56dca836dc3eca0cef0fceb6e543dca1f6705ab82fdc143e0c9f04cfb0084193a492f32e79c91db72a1ee50fb382d5c17ee0a1f064f8267df1e2d4c50b9765cd7b72a0bf7050f8267def2a91850506858c5b72a1ee50fb38339c16ae0bf70ffb8287c2c3e0c9f04cf8367d9c6aed350b2782445f26afe84f69af6e543dca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 174, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h100, h106, h113, h121, h124, h128, h145, h174, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(37,true,true),(59,false,true),(53,true,true),(7,true,true),(45,true,true),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(59,false,true),(53,true,true),(7,true,true),(45,true,true),(31,true,true),(55,true,true),(7,false,false),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 90718904295555) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846089)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 31338833174537) (leaf 31338833158153)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 59926403964941) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384938639) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 33538661834773)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802505322675)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362575929) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 1646665)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59929625468997))) (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 130306960662733)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 131405666967695)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088))) (.fork (leaf 1744981) (.fork (leaf 134704470319301) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 1843297))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 106390194929471083827036192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991730552880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 2023543)) (.fork (leaf 69827109511223) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 136905775554745)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980598971)) (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4538831) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))))) (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825630286)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))) (.fork (.fork (.fork (leaf 2348851203) (leaf 9060786307)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 117273036364967636236304517) (leaf 12644987756547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 23641312026627) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 100615985488007) (leaf 31337759285257))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 1946378251) (leaf 1812094987)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10403078283) (.fork (leaf 88521223397517) (leaf 121506572230797)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 125736550106432867944038544))) (.fork (leaf 21442960056323) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 127550160291364786691915910) (leaf 57728185999369)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128759233702948603344208010) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 66524816023605) (leaf 94300641405253634983526424))) (.fork (leaf 67623924949019) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 4362592289)) (.fork (leaf 4362575905) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 1630279) (leaf 98530627489893313900199942)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 99740291233316286277107722))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 112713566560397)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 51133264076869) (leaf 64327672078421)))) (.fork (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974708232082422267924))) (.fork (leaf 134704470319253) (.fork (leaf 121510599237781) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 140202699579551) (leaf 64328745918563)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 65427854876711) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 127008828350631) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 140203773255855)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 112434676557187077582389300) (leaf 113039213253971786519593046))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 141303956283625)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 68727732084845)))) (.fork (.fork (leaf 4309251) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4342029) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4243755)) (.fork (leaf 4227373) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4260161))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4292939)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4260185))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4325725) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4309357)))) (.fork (.fork (leaf 4358509) (.fork (leaf 4276597) (leaf 4505987))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4456847) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4424093)) (.fork (leaf 4489629) (.fork (leaf 4456863) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4489643)) (.fork (leaf 4555181) (.fork (leaf 4440499) (leaf 4473271)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4407751))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4473303) (.fork (leaf 4424165) (leaf 4522491)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 112160387203096) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 112161460944936) (leaf 98967589650476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 14698266670) (leaf 100067638165556))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 5702213))) (.fork (leaf 5784135) (.fork (leaf 47518786119) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5882565) (leaf 48995361355)) (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩, ⟨(sz.scStep1C 10 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7b303b340d9a1acc0acd80b3073341998099b8233003343e9a0f4c074d86d302d3406983a9bc1a980a9a094d00a60f26c1c980c9a0a4c024dc3898189a044c084d801307e341f180f1be1b8c0b8d01c6876303636058c098d00c60f46e0e8c068d0d4682a300a361c8c0c8d02460446f00460f8683c340e18361b05860186874303437028604868043078360e0c060d05060106fc3818181a040d04060006c3fe81fea07f41bf5c17e807ea1df506fa02fac13e803ea1ef40ef5e06f41af5057a80bd073d60cf404f5047a007ae1f740f7503ba0dbac16e806ea1d740d75f02ba04ba805d43ce81ceb033a0d3a829d009d70e3a063a811d021d600741fb507da03daf0dda05da80ed43b681b6b02da04da806d07ad7075a035a86ad02ad602b41cb5065a025afe08b400b50f9a83cd01cd61b340b35019a0e9ae0d340535049a804d078d60e340635051a011af0e1a061a810d41068006b0fea07ea81f506f5705ea01ea87750375605d409d500ea0f6af83b501b5435aa0ad402d587350335409a811ab803507d541eaa07541b5582d500d543aa81aabc0aa812aa01550f2a072ac0ca814aa02541c55c18a808aa0854005587e503e540f28372bf05ca01ca876541b280b2b04ca00ca87a503a57034a0d4a82a540528392b064a024a82250025787c503c540e2a1b140b1580c5074541a280a2b8245004543c281c2b030a050a808507057c1828082a0815000a0ff2c1fc80fca1be40be5c07c83bca0de405e58279007943dc81dcbc0dc835ca0ae501720e72c19c809ca08e400e5c3ec81eca07641b6582d900d943ac81acbfc0ac812ca01650f320732c0cc834ca0a640265c38c818ca046504320032c3f481f4a07a41ba5e0ba403a50ed283690169609a401a50f520752e06a41aa505520152c3948194a04a408a5f00520f9283c940e48364b0592019287490349702920492804943c481c4b03120512808907097830901094104a00241fc583f101f143788178b80f1077141b880b8b04e200e287b103b17e06c41ac5056280b1073160cc404c504620062e1f440f4503a286d102d1603441d4506a202a2f04a200a2879141c880c8b0522012287110311702220422801107e160f8407850dc205c2f80e1076141b0a05840985806107a141d080d0b86a102a140508390b0642024282210021787c103c140e0a1b040b0580c1074141a080a0b8241004143c081c0b03020502808107017f060202028201400083ff307fc03fc86fe02fe701fc0efc837e40bf013f300fc0f7c83be01be786be02be405f21cf80cf9813e023e401f03ef383de01de436f016f301bc0ebc835e015e7c12f002f21e79073c033cc34f014f202781c79c18f008f20879003c0fdcc1f700f721bb80bb9e03b81db906dc816e026e601b81eb9075c035ce1ab80ab9015c0e5cc1970097208b800b9f87ce03ce40e721b380b3980ce074e41a700a73824e004e43c720e380639828e008e438701873c0870107200390fec07ecc0fb037b20bd803d9c3bb01bb205d809d9807607b641db00db3e1ad80ad9016c87360336604d808d9006c0face0f5807590dac05acc06b03ab20d580559e095801590f2c8396019660a5802590e2c062ce04580859002c0fccc1f300f321b980b99ff01cc0ecc836640b30133300cc0f4c83a601a670d4c054c80a6439301933024c044c802607c6783c601c6436320b1803198746034640a3012338046078641c300c33050c010c870603067c0830103200190ff407f4c0fd037d20be803e9c3bd01bd205e904f400f4c3dd01dd206e81ae9e0ae802e90e74833a013a608e800e90fb407b4e07681b6905b401b4c3ad01ad205680969f805a079a41cd206681a69829a009a438d018d3811a021a400d21fa80fa981ea06ea417500753c3b501b5205a904d400d4c3d501d5206a81aa9c155005521ca80ca9812a022a401503e53e0f2807290d9482ca00ca61d280d2902940494e01281e2907140314c145004521c280c29e04280829001487f203f2607c81bc905e401e4e1dc80dc902e404e4c03903d920ec806c9fc3590159202c90e640664c0990119200c81f49c1e900e921b4905a401a4c3a901a9205480949e01481e49072481920292602481c4906240224e084800490fc407c4c0f1037120b880389f0ec406c481624131003130f44074481a206a270544014487224191009130444004487c203c2781c206c24161203081d09834201424121002138782038240c10141301040e04830201027e080800090ff883fc01fc61bf00bf101f80ef8e0df005f104f8807c07bc60ef006f10d780578f01780e78833c409e011e300780fb883dc01dc70db805b880dc075c60d70057104b800b8f879c039c40ce21a700a71809c071c418e008e3821c001c43f601f6303d80dd882ec00ec7876c036c40b6209b001b187ac03ac40d60356382ac00ac43960196302580458802c07cc7f83cc01cc436620b300331874c034c40a601263804c078c41c6206300a31808c070c418600863c106000621fd107e803e8c37a017a203d01dd1c1ba00ba209d001d187b403b440da035a3e0ad002d10e6883340134608d000d10fa807a8e07501b5105a880d4075460d50055104a800a8f0f2807288194414a004a30e28062881140214700280fc883e401e461b900b9101c80ec8fc1b200b22099100c80f48c1d200d221a900a91c052039220c9102480448c01203e220f100711e1b100b1101888744034460510091100880f08e0e10061105080108c3820182204100811f00080ff083f840fc037c305f001f087780378702f004f0807807b860ee006e10d700570f01700e708338409c011c300700fb083d801d870db005b080d8075860d60056104b000b0fe1e600e6103308298009861c600c6102300430e00601fa107d081e806e860ba003a10ed006d0f02d004d0806843d401d4303500d5082a800a870e50065081280228600a01f2107900390f86c802c8406421d200d2181480248402403c43838801884144202201c2183080108410400043c3f801f8207c10de005e0c07803b820dc005c1c138003821ec00ec181b006b0415800583f0e60066081304118001830fa007a081d006d0705a001a0875041a800a8304a000a087900390781900290404821c400c4181100210400803f0383e001e043700170301c00ec0836001607c130003021e8107400340c3500150202801c81c190009020880008187c003c040e003603c160006021d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c6986a487f4c159617db1148828a250d30c0105a48231c158e0b3b075d834ec16f6097b1860823024753080b048583c2c18160d0b04458356c10761f9b1ea84faa63f420df89754c3aec12f536a986dd83b1a4d530ded072e829744e5217dc9154c5e3411813ca98514832cc1796088b051d4e2a6554208009454cb0042f3530a984318318c1d7a0b2306594dca611160c4a9394c35243fa60acb0bed8b52414513d2984008358415c217809294c83041181392984008338412c217809094cf52414513e298ff4820641d513629860083924129208611cd04c8a615e60cb29114c2d9c1ba53c29859d82f1a5853089b06058366c7bc22ac89414c2e2460530d0b07a5480a617160c4b06058222c1b3617db046d8be2267930b8905b485f727b93090d078e83b326b930c0105fc837e412b208b90460487263f6209489f64c922416692ec9860082c441c2208c09d64c29c418912ac98fee82a6c1d360d0b0585822ac3eb627489c64c7f743f160c4b06858222c115608db13a4c7de411f21f63044183bf41d793d49852e8b52619ba0cb29aa4c312c649125498400835241b36179b0fcd8302c1a16088b05c58272c1e1632498fe8820c414a2095118f04d12611360e9b060582c2c1b3617db0fad8be267bc23d509bc4c30041c920a7b073d825ec1af60b3b045d83aec1b760d3b05bd82fec150e094707838281c158e0ce70460833045112092d13f089c241afd24898542839d41109288987a283314158a17ef05b78dc2614b20bf89384c2cd46be21fb5073a8bf8410020b3504e282f141a3e17b905b785fa4102208c311f88c0243ef208f906ec82a642f020a8504058214470130c0b05c5820c2601308010595822ac18160d0b040587e2c2f020ed10fe848fc61bca0b5f04a982b926be330d1075a822d459e217ef1378829642eb23cf105b749bc6166a0bf91c8082dbc16aa3cf18bf282e7a59e32bd111d882a6417f20b6f06f285f9418f20d9904bc82d7c173e347112b88366c18160b8b0482820c24ae30b350fee83af410c60d1f061a8351419a21fd105c58312c1816088b0bed8236c7aa13471840087f743ec60d5b06058202c1b36085b0bc083af4111a0a8304c989b82476308011d988356c2eb60c0b06858202c2f560d9b045585e0471620b6f06fc888c41db20d1f146887f7469630863045183af271630b3506f28238416be1779076c837645a420d1e9d98c2cd43ec608a305518a0c41a3e223105b78379416be0c3504a283b641022177905958302c1b3617db1ea8488c61bf20bf9069c8256416be09e505cf4a0c63fba1fd304318318c5fa30ebd065985e6c1a16083a95e8c20043fba08c306218250c16de0ebd06fc82fe417361f9b076c825641c16088b05cf87eac1e1609e50bc082d7c1a720d1f0bb18a3461da20a449868c30045e220a9906108854416de0a5917f04ad461a9209e906f4828a27aa31fdd0fe987d8c11460aa314a8c3af43f460cb290a8c2d24166a08c31e4883a8c2fde0c851d7083154176a0ea907348ce4418160b2b07758356c16f20db50fb183b64170a0945068f4ce4610020d490fe98202c159617db0bc0828a411c208f904558342c13d6175b06da87d8c1de6229185ae832ca79230d4904f4837a41452230105658238418160b2b047c4bc4617f20b6f04618ff8410a217e9059a83a8c2fde390105aa82e7c1022083105c585e2c3f160c4b06058382c1a16088b06cd830ac115608db047c87d8c2f3239809808c342c3f1608309ff0c22145fc30ea30bf74df861d42288093f0c2c3457c13be19b7085d6a57c30ccd0746823fa47c30c0b07754f7863fba0a431ad04d786166a0bf904fc837143f7131e1851482b442f013ee1854d87d4c6dc30d0b06ed49b8611260dd29d70ccb8416692ae1868582a6a65c308d5064248b8618020b35053d839ec1af60b3b045d836ec1a760c4706738230413a6087106ba85e9266c3080b0bc048d86106634210be982f4c1c260c5304394a5861c923161853d835ec16760dbb05738339c4e413a618fcd8a98611160f0a9930c2aec13ce34209e30c20f41376206106dd8369c16f928618bd8821c44e0120618419834ec197628a1059d82aec18a60b6704f3821cc1c2617d29ad0c350c1d7925a184a48e68618e208c094d0c2d241c92094906f882ec41d5136a186058356a4d430809068e839225543176104f085e0245430abb04434f2861816089a9650c356412b224a185be8e286157208c09450c34ec19760b3b055d82d9c13ce27219a1082f4a76430b7d0fd08329c65820e489e90cd0842fa52d21861a825126a431fdd0bd58366c1d7a0e030681821127c430c0b07058226c1e363a21856e85f7254431f6106f085e0244431f5b06da82c2c1bd53421859a820cc3fe617f304394c08612b20d5915e04ff0615760ea697e0c3004107a0a59072c8af06118233c185be826ec1b760da696e0c2cec194d35c18fee8f30410c60c830fb1839342eb62ec186858286a6d830c0b06cd49b063ff60df89d60c2cec3ff52ac18ff88392265830b3b053d48b0611760e869e60c218c3ec6084506ad8302c2f5528c1859d82dea61830e491060c27c41d513f41855c82df25e83083d0be18270c16f93b4186ad87d8a56830b3906fc4cd063fba0843072183af25a830d4904ce87f4a4a830b49041e82a5418ee0bcf066f85f7c1c7e0ec305e182df4194e0ea7059d82aec14f61f7b1c20c392412920bf10fd883aa27f031f6305e687f741a9a0f0305464ae063fba0ac50fb18e604187a0afd05468a20273031fdd075e8220c2ef21f790bf2821626d030d490fe983ccc11660a289940c35241cfe09df05144b206192a0b349a40c20f41b860ac305be4a2061a5a08c306a64820617860ec305be4bc0612f63701875d8281a4e0308c10754832ec15761f7a9180c20041a92083f05df83bfc64013901841e820cc18460923078285fba5c03080106a485ebc10de096f1900c5e041452090b1600c342c1395340184008352410160acb0bc082afc1451) (ReplayFast.packedGroup 6 0xb3b0ff98e1e273ab21950bc04a7561802083d046382d9c1ba63c95048982c4c64720b7d05c6836e4199a34d585868230249ab0b4905bd82fec128e0d2707548282415ca0ced05c685e342f71335585a482cd418ea0e35051a8955677720ea89caac300416920b35041e820cc402a0b670bb382cec11760b7b05c38251c194e0ae70ff38311c1d52342105f98282410e60ae504728244c13720eb9041282df411821f55046c835c43f4929959e4a8f7a47d0921958bec823c412c92e95841e82a1c1d0e0b3b045d8231c154e34789e4ac20f41ba60bd3048982c4c68423239077382df411760b8d12f249c56186a33149d8ac2754562b1f7107324cc5618020b49041e8805416ce1767059d822ec16f60ca7071383aa4682a09b9075c82df411820b130686839c418d934159cf28fa1412e208930686831b2402b083d06e982f4c12260b131a108c8e41dce0b7d045d82e34137225e58fd385e0a73cb0b8704a3820943ec921e5860083c44122208c09b72c7fec140e0b3b075d82dec12f634e510e483aa269cb0b491f1482cd271cb2ec904dd8d9946ec920e584198339c1bce2d389bb2c2cd456ca083c9db2c394410612b65869d826ec490a28a1059d836ec2fe61f9305b38369c45b121659764826ec5132366586dd8369c69013a65859a820f4574a1fe905f88d7141c920b130489829ec1af63239059d836ec16fa0ae706738f2e2574b0b49059a820f44d4a0b1304898fbe464720ea905be820643f620a5318b0825224d4b0b49059a8d71415ea08191e224f2967c4a35049652c266417320d549252c2cd410120953061a834e415ca094706a382cec11761ffb05538c3147a093d258ffd8281c6bf20b3b075d82c4c15ce08e71e904f896107a0d3b065d826ec16760abb06dd82d9c13ce0da71a108c31417a624850be987e4c79b13fc59f02831225f8b0b49059a8c3144a820ea70ff48206415761f7b07544d716688a2ac11b224e716107a083310628c314798a0b3b05738d08410e608531cdc8a0e469b13cc5841e87fec16ce0bf906e983964517130c59040820f2418b0833065383a9c16760abb05b38279c68422e4504394f516107a0a7b1a2282cec17860ec319f44c5165132350490a2c5f641bb208349722c214c13a5364586008a264688a25a09522cad046d313245859a83254109d3c458be98a1641d513445853d835ec16760dbb05738339c7a413f858bec8de125f0b3d290fe84de1613aa0a6493c2c231c16ce0de706668d08416da0bd296c2c3b1c1b760e0692c2c35243fa60e9504ca836d2430b3de906e94fa16107a0ca70bd382df4171a17829542c20742eb60d0b068d4f216112609d29642c25541e4934858704833b2490b0833069d832ec16760abb05b38279c6e0b08731a108c1e2760b09531cdc4ac16620a08069982c254c73723d05859a837145bf13505860083444142208c09482c5d9c620b08bb0623484165102081c9f02c29ec1af60b3b06dd82b9c19ce342104e94881615120be50444830e41341240586da835541d620aa49802c200411f20b7906908dfe617c2178093fcce2a411f13bf9860082d241a620b310524828da5bf30d3906fc4d7e6107a1ffb1cdc82cec14a633e890fcc2e0c16f93ef9841e82dec3ef60cfb059d82aec1b760b6707538379c457134f9840082cd41dca091505d7827543ee20d6506748228414713b798fee83af419860d9b06058316a5af30ccd059a83774162617d306e987fcc12da1f5d133c4d9e674f2083c933cc2c4c17593a798ffd8381c16760dbb065383b1c68f30b7d123cc34341999387984898a1e616ce17d2983cc244c2fa5207986538c8e416761ff305b382f4a7773083305bd833ec16760dbb05b38379c4b733ad905694e6e63ff624d905034c6e6107a083304f18f8641e3e0dd3059c8239c6e020df8915cc2df479733421166c4b2e61bf2176d0ffd8e2e616760d26945cc294c16f930b9908c82b1a4173083d04198231c158e0b3b075d8329c15ce08e705be8b4e610e634210fc982f4a7273083d05be8ae6455b20ca69f1cc250c18860ebc9b1ccf78474c23d289d1ccdd643ff52a3991548333264730833065383a9c16760abb05b38279c67b12839860082f4c514208e7075d8281c17f20df9052c8e28267b3342111ecc21cc10a60bd296ecc20f416f61f7b14ac82cec15761ffb075382fe41bf20e591fa04eb6612260872956cc2cec167226c0916cc5f4c79b30b1305be4b36614a60bd29a6ccfd6416f924d9859d83aec15ce08e71390483666eb20a7a9facc396417f12f598bc985d4a6eb30b3b04a349d661ce20a689dacc2cd4192a1fb104a4829a41cf608bb057d4956618c617d506224a56618020b7b0fbd82cec15761ffb065d8a06274b3095d0bed832ca64b32b510bee4896615e617dc9e2cc298c1966095b070587f6a70b30d5d13944a1667bd20b7a982cc26d456a227990fb14be66141208e49bccc302c169527999b5082b2a77333ca10bee4ae66107a2fc105be82fe475820ca69accc7f4c1d5617ab0bed85fe419660c6304224ba6618c60cb29b4cc2fe41bf20f3917e04aa6615ea0bd2994cc32ec13760abb06dd8ec6269330f3b0bb68e26611760b26944cc34ec197609bb059d82aec1b760b671d8cc279c1b4e083d04198a28468420a53042985f4c52330b7d188cc384c10e52119875d8239a7c330c01041e820cc13c60de3040f8374c16ce08e7059d83aec1a760a07140ccdc2411813019859d82aec3ff60cbb075382fe477d308c105ac82df267d30ca705be48fa675820bf89ef4c2cec16cd2de9845d85d9a6bd30b3506e282f1411dd29e9860585f6c4ad121e986a487f4c12ba0d5d1e5449ba6196a0f3506b24aba61ce60cb29974c240c1be522e9859a834e4186a0df915348251271d308010fee8310c12860ebd06cd87e6c1816088b05c583c2c2fa21fd105608d5a616c2178092b4c328c196539698bed820ec18160d0b05c58242c72521fd09334c236c6e521fd09534ceb04150d326986a482ea42f11)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea10650828a451020e5d05d483a2410393ac38400835243fba0d091ba183af412720dfd04fe82c041e020ea1144085d4c6a05374384008352410723c4316a14cd0e1c9229a10bf8823025a870dd10fe84d50e10020d49077682fb41a9a08130be085e041462093107518329410b1324384008352478870e9104184b10e10020d490bc0828a417320e5d05098e7727f07080106a487f743fa629fd04ca8a80c7c060d5b0bad87d6c6fba0c0b068582c2c127a080b0565833ac1db608ab050d8346c1bb60e9b047c87de45a821f9906fe827f42f020dd90bec83a84510239030679827cc3faa17530bee8d40e14520e5d040e4e40e6dba0835052e8fb744ed93e038fe987d8c1de62b1d16a08a00a540708010fe982afc190220030fb183bcc563a2803870587f6c55d1200386a48356c2eb608db06058342c11160e8b04558312c3ef21fd10bb4836141ba129fd8fe98e3741a660b330bb9830cc1b9a0ea3040087f74517a09f506fa82fd4157a0d57056f83afc177e087f0680832041c7a0eef1d9e823e43ef20a9910be85d6c1a160a1b14408e394167d217d85a482cd43fa608330fb18348c3ee60c63070f82714667a0d0b0515834ac16d60a1b042c824e451020b3f05888bb241a760cbb059d82aec3f760a7b058387dec13ce34e50439833541d0a08510fa8820c418d2084b062482c2c16e20deb0732838941b6928bd8fe983c8c6fba1f63057988cf411f23b3d84558acf61a16333d8fc58b3d2467b080106a487f7414320ebd06cd82e6c2f361f9b06ae8302c1c160d0b044582cac2ed60eeb0fe58272c1e161f7906da828a4594a178104508328419d137dd840087f741ab6175b06058342c1b3608ab075e8286411f139dd8ba98207253bb0dfb0583833641d093edd97ac820725dbb097306da4db763fba1fd30bed832cc4b0a09eb077e8342c115608f8926ec302c2fb538dd8fe98857444ba08df055f82574196617db0fed8302c1c160b8b05958356c12b61f790fb18298c2f0a1fd090aec20043fba1fd3050c8273c1c5e08f914f482caa44bb1fdd16a08e1741e460ebc922ec25741965385d8fe98366c2f360c0b068583bac1076258512b44ee763fba1fd3045e832f411c60ce3057183b8c11661fd7049f831fc17fe1fff069e828cc1266251d168e8da0415960ecb06058382c1656176b07758356c563a08f90fbc87d8c49ea0db4958ec256c4639331d84048fbb2463b0f2b05ad8ee325a3b337506a88e0224a3b0d49073483d241a92216505bf887b41dda3fed112687e247dda175f1e7a8302c12d60e5b1bd6892b414c6096919264ffb61e6a09d505ea85d7c10123eed1fda85e7c73da0e0b04ad82d6c465939ed84008392c14d6238c90f6c9db451d93eed859a82bd410ea34e505bd85dec3ef60b3b045d82aec16ce0d470bc38e1b251db224d1e7a8302c1016096b0bf58adb24edb0d4912268beb256db0801059a82bd410ea34e50fc482dec2ef61f7b059d822ec15760b6706a385e1c70da175f1fc285e04151a3b6505a68bb043f15386d84a98239413a6089304124feb61d060b7c97d6c23a42fb937ad84ea839924f5b0c0105a4825241c920c710fd882fc43fe2270092d6c300416920ca707538369c16760abb06dd829ec3ef609bb04a48392417e21ff11a56cd0b41d5124ad84ec82992715b0c0105a4820f46eca3f4d04a48392418e21fb10460827c46d99232d853187d8a7a5b0c01143082d226a5b083d053d835ec16760dbb065382b9c19ce342105e988d84545b0e5305be4c8b612920e490ff88df34685b0bb10460490b615963e2107654a0b613b208c30fbc480b61012095314b04bf361e260b7c9be6c300416920bf10ff883aa44b9a08c09ee6c209411c92dcd844d8aad41d3525cd85bd833ec7df20b3b06dd83c344f092ecd905a8d5326d9b0ea905bd87dec19f60b3b055d836ec16ce0ea706f38e336684217d305898244c5a993f4d841e829ec1af63445059d836ec1626091306538b53641ca0b7c9aa6c357475ea0d4907348893417aa17691d268d9361816264d85c587f42749b0e5b05318c9364cd21f629126c3a8c451a1fee9626c37647369344d845085e02489b089b054d83a6c18160d0b05858396c11561f5b1dc6c7de43ec60b85053148e36114a0ca506e0826c26b1b083d0fd88252414f60d7b1ea282cec1b760b1304898329c16fa30c5107248a3618020b49059a820f410ba3a0d0bb78f894178a39751a8283aa411aa1fb11dac825242ea20a7b04bd8f51411820b3b075d82c4c194e0a0705be8c31415720df89d06cb034541b0db51906c37ac441b0b0b04258b3d2581b22f504008202c1cb635f50bc082b445f0a1f8b06258342c111608ab046d87de43ec60dd905314d7d66dea0e0b0fb58b29411f208ab068587e2c76c936f58bc58ed924deb08e11bfc4ebd61aba3681197ac2b2c45eb0c0b1e7ac2e2c59eb1fcd04184d3d6179a0f4c927ac20041d9609cb07058342c12b6090b0531837642f020d5d16524cdd615960d5d1b404f5d618162d75858d82b726aeb0e0b078d82b7272eb1f7b055d832ec1d4e350518628b7626ceb0a99133ac29c411261fa504238311c167608bb069d839ec5d920948943ac33a4181617ca903ac5d7c7f6b0a7104498aed26f6b0a65073285f6419e12bb584048254c7f8923b585388224c7c4a3d451a8282522736b2ca50bc04a6d61b6a23e10405486d6486a0ea89f5ac306c5d6b0bcd07264dad61a4a0d54935ac32842f013ab5877883a22556b0c0b058582b2c109636811a5ac3544106124b5853082302716b0c0b05654a2d6418a3480985ac7fc4118120b58fc18e9927e6b3e390fee4bcd655c20f4a9b9ac26242f120be507784acd616f63ef9059d83434118e0a27045382d9c5af1293585f2884d2626b08951a7c484d610020d490fee838641a3209cf0717828a413aa1f7106324b0d6181634009a1ac2aec130d2435859a8254c146a0a090572480d618020b35041e8371417f20df9079c82ce477d123d5859a8329c6472) (ReplayFast.packedGroup 6 0x83d14ad8cc6c68421ff305738c8e416761ffb19d54a56e1802083d05b38deac11cd2e5b859a820f415ea08f51a7282dec3ef60b3b055d87fec16ce0ea705fc837e417a6394b0be94be6e73360af51a7282dec3ef60cfb059d82aec1b760b670753889aa733728eb1a108f9ac66d6083d053d82d9c6ad617d30fbd833ec1e260d13055d836ec1d4e2d4c9c4dc32ec64c23e6a984dcd08447d5209b84bf822441add2f1b845b822443eed271b86ef8a26276371f6f044885dfa663717d31ea58cfaa7a370c01041e8f1ac5fd61faf1d0d82cec1a760ca719f58239c1d762baa9d0dc30043ff60b6705fc85f4c67d6095904d28369c14920dbb0ff8826ec11812feb9a728fbe416f60f13059d8a1e267d7206b041e48fae10660bd30be98214c1a2608729cf5c2cec15ce342098f5c96b4513238eb053d835ec688a0b3b06dd82b9c19ce342105e98214c14a629189c75cc8b4180128eb85738279c1bce0b3b055d836ec14f60cbb067d8d5aa66d70b3b05bd8329c7b56356b860082d241c920949043885ec44a513e6b841e834ec13760b3b06dd82d9c1b4e226b9c1585f4a78d7083d053d835ec16760dbb06538339c40d70bd30be98294c5f9937ab859d83aec194e2bab85038ceae17f22ca106fc4f6ae1af60dbb1a154d6ae1b36179b06058342c113609cb192c4faae3fba0e0319744daae3efa1fdc9355c31c43f6228689555cde641b3532ab859d83aec1a760a071ae44d2ae153a0e0e9255c2a74142d38ab854e830da51570e1d04c74c2ae193a0f1d04c74fcae10020d490628836a42f020f2104c44ccae3fa60e730400835245d160d5b0bad8302c1a16094b139483d2c14360f4905d482d3413120aa107784f0ae7f8209e69615c2bf41e99342b841e8d11470570d1307898b5326057258b075e480ae2fb628529fe5c3c0c16992fcb8fe985f6c6b3217d506594af2e18b20da499e5c289c1c4e0b3b045d82b9c2ece39cb9a108a72e17a617d305898c62a7d971fdd0fe98bc2c12ba1f63079187f3410623cd305c54b32e3ed21fd09a65c3b042f0124cb95c58ba2a71970d490fe985f7414ba0e5d13948302c17160d5b0fe88b52c3ec5234b85be8f52e1a26323896a5c7da415e6242d05144e52e100621f894a5c32e416f9314b84868ca4a4297080106a48952450963d510bed820ec14760c0b06858222c1716090b05e58c9225097080106a48356c11b60c0b04458202c1596354895c5c20041ab62f0b060583b8416c2336092c5c7f4c3ec61fa315744c62e107a23d5145c4fa2e1dc235689745c7f743fa61f6307918328c49161fa30781832cc49ba3eb49245c7f743fa60ebd1b318366c15e63b989785c20041a920d5b046d8302c1116080b05658312c5e65350b86db8224c10d9390b8fa883a1252172593167a4c42e1802083d058c83c6411320b3705e7820bc1a5e08af04208a7cc7fe63de10bcd8342c4e6609cb15a84ffce3fba1fd316b98ad4460b209cb05e58342c1116179b051d897ce1e460ca314a84a7ce166a0975047a8206469ca0b7b059d87eec160e1f51058248bce10021fdd06ad85d6c18160d0b04058366c11560a1b1c2987de449a60ebd041c8320c2f020e0d14404b5ce3fba1fd31c398214449660c0b05c58356c10621f631e9483c8c1946090b07858342c1116083b0fcd8a54270e7207306ad8302c4965207385a482cd410661f63069183c8c194617a314188fb241e9e0b0706438271416760ebb05bd82a1c15ce0efb04a282ed4126a0d350754821cc3f62175d0534492ce10020d49040582b2c7a5225931799c20c46c661fd09399cf7841b36179b0fcd8302c1a16088b05c58272c1e1629338400835246c722f8504188d8ce76ca0d5118f04e8ce16f61f7b067d82cec15760dbb05b383a9c1bce23d29419c20c460670d9b060582e2a7fa70a2906b9823a41b6927d38fee82cfc650228a9075e48f4e166a083d064a8e3326ba70b35064a8e2b273a70e5505144a74e166a31d3864a8e39243a7083d1a40833342fa60bd305898360c16f932d38fd88830245a728c11a724f34e18160d9b0bed8a54249a70d5b0bad8302c1a16080b04558286c5aa53753847c8a28c3ef13b538fee82cac1ab623538fbc8220c3ec52d53980287de410021fdd0fcc837f46fc217809f29ce39474ca36539a4083a9c4b5a0abb0fbd8d39244a70e730fe94f14e1e9a0b4d075085f042f013853937a8200250a70d490fe9832cc4e520af304f9821a444421f6295c9c7f4c15e608f30fb18ef843ea535938fb4828a24b270b8b1b608e3225327083d041982d8c13c60de305de8208c1ba53a9386058202c7a513293879683b3245270c011c728e2b469020ca706d382cec1b760a7b04dd896825e271fdd077e82c8c11f236dd060582caa462708010fee87f4c1ce62e13050c832bc11f20cb3126e82caa5c271fdd0fe989f8c3ef20b2b04558302c1a160acb072d85f6c3f160cb3069e835246fc62fe39d91828a26fc70bd5053149f8e3fba088305c28b78c11f2326305954b78e1a922ce31d718c78c53c70d5d05144c78e159609cb06058342c1716090b14514eb8e1a9209d50bb4824e46c9a0e2a9671c20041142326313264e38e1002178104058282c18160e0b05a58352c56453b63840082b2c1d9609cb06058382c1a160b4b06a582bac121621450bc083704564536638fee8bf443fa53a6385c48bcd42fb9326386058396c14c53c63840087f741ab60b5b0bad87d6c11b60c0b07058342c1616088b040583a2c12960acb07158366c2fb60c2b053582b6c1e9608ab050d8346c1bb60e9b0625823e43ef22d41050c88c8c64861fd318518917251473f2304004c28e10020bf71f91c20c43fa209c11a2649c8e1a923b238fd4820c256470e89043283bc24647080106a487f4c12660c330679827cc3faa17d506ea85f74758624231e2187f7477860ebd0641820e46a863fc29211c20041a920a31071883a24186d3fc386a4828a458860ba91d5a4ef0e10020d490fee830f41bfa09fd049c85d4c1e02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34b497e7c352464d21fa9180883d2a579f0c37040a8908a479f2acf079b4f73e10020d4919678226c1d360c0b05858202c1596084b051482cb47e1d3acf985c8374a559f289910f24cb3e1a923f7719a789d3c14520acb060582e2c165a2cf49067c20041712178907908d32a4e9f0e69042e8b53c6f1d334f944c887945d920e0e96a7c2f943fca0b490fee820f4513221e505d7836bc12a6089319e588f541ba60b67059d82dec1d52097106368a13e1a1a23369827c35243fa61f69066e88a3a6f1f0d49144c887945d920e0f05968863c16d21f6905ee8e63e6aee0b89181487e2a431f0d490fe985f741bda3b0f1e4785da43faa228f9cb48aba2791f080106da83bac1bd60c0b05858202c10963f0f9abb820c415a2270f872885e02761f08010fe983cd41ae62e0f0bed820ec72d20c0b068582b441716090b187d4b83e1a921fd30659897dc12d20ad1167a820041716178b0fc58212c18160e0b068582c2c1016086b053587dac15b60f4b06f585e041d120dc11e6b497de3fba357705c58302c1c7620569f7bc231c158e0b3b075d82b9c11ce39ca997bc5fa47cee08c305bf85d5c13be0b3f073f830bc2eee3f779ef08366c2f361f9b06058342c11160b8b04e583c2c4aed3577859687f424aef0b2d14994e5de1ba60ced18bbce2e416cd21778fea8aba27cef0b350fee87f4c700e0b2d140b82dfc2eae09df059f835fc145e0e7f06ef830bc2eee0a6f138b837b43fda3887044a8f4947eae33370fe88e5a41716084b060582c2c159617cb071d837ac65022737105b8d2dc1b6a0d73165bc815c196534b784ea82f5412be091f04a98b4da416f0d490fe989ca411d22edc939bc22d411122b3785ee833a2666f1fcd149b48cde16fa0a031fcb4b4de166a0dc5069c830d46dcd29378400830041a920b35041882e2c2f161f8b04258302c1c160d0b05858202c15960eab043582eac14d61f6b056d83d2c1bd6328104b482b4413a217690bc08247c3ff20cc106e28230417420ef9054c8f35c196a1fe506828267c18b209ee9e6bc7f4c1d120db50758835cc2f8a0c130751890127eaf0d4907a489c8c1716178b0fc58212c18160e0b068582c2c10160a8b04a5838ac2fd60edb071d8322c1e960deb1b8b8ce5c17ba0d490fee82ea410d23c6917cb822d440af3eab1fcbc7df476f12f97840083a241b6a0f2106ea83bc2672f0d49059a82f74175208691e348ea5c1b6a0ad50bea83754123e095f06e28a45a752f08010fee822d417ca3eab1dbc8323417260cfd047e837cc3f820c63110285e026e2f1fa906a449c5e1aba1fd3167a82e2c10960c0b058583a6c4a2f17dd073989ca2522f0d3904a98db9a422f1f7d075e4f85e1a920b8b044d87f44106217dd0fb487ea465013c178ffd8e7ac2fa5341784b482b4469960988940bc20041a920c430bf68cf9c15020e81074882f5c6bf533e78400835247c8e2d411773826041b020a3107188262455563f349773cfd9c54cd36e786008e6e41df2082104608368415ca094706a38939e167608bb05b383b9c4e4120e78631837427ecf080106a487f741bea0bf5055e8237c1a020c8104a68306c14360c0b068587e2c15361fd1041885f743ed21fa91a004a99e538e32f51a538226c19360a9b074d8302c1c160d0b05858202c2fd60d9b072583d2c1436084b0fe8820c4554e39a704e78fcd2734f080106a4828a4620e09691d31826243fca0ec106d84aa9e10020d4906648989c11023f2a9a53c20041a9217dd1793833244c4e08811bbd4bc9e1a921fd316938273c1b920b331f9a8d5d417352d2786a4828a43ed21fd105c585e2c3f160c0b07058342c7f8d262786a483d245f8e17dd0fd4820c41716178b0fc58302c1c160d0b05658ff1e2fd6238697e3c352411360a9b074d8302c1a160b0b04a583d2c1096083106d48dcd2538f08010fee8ddec1c32091904e782204518e089b054d8302c1a1617eb050d82a34141a094c9463c35243fa617dd072e89aa418160b8b0fe887da414520ecb12168382c15e609f304c587eac108a0dd090a3cb32c2fb93e478fee87f4c117a0f33045982fdc12660cad1e23cd11c588f220d074d4d11e1a9217dd15438302c159617eb1ac387ea41062178b0fc58382c1a162387872583d2c143629069ac3c35246d021f690fe885e2c3f160e0b06858392c1e960a1b18834aa1e1a920b8b0fe8820c43ed21fa912168da02710f0b35044a8f892610f3f3506cd82e6c2f3635ab06058382c1a160a4b05a58306c3fd609cb041d8b01c520f0d5d1883c20041a920a2905b482e2413121fe506d88280417820a8d04a64b01e1a921fd3072e884a2700f37fb053785dbc149e086f06968ddea6ff70b3516fd83abc127e1fff042783c5462892dfb8596897ea6bf728331f9a497ee43f60c0f05478ddec131d21fb859a83c5455f60c1906e783cbc62892afb9e7d820bc6ef60a2e9e7dcd4141a760b3b05b3883ec1afe271a987dced942f0120fb9bbd82b7c177e32989bbdcfcd44ef722f506cd4edee1a860a43046182dfc2eae0c2f0bbb89f4a4af7083d0419825f41afa08e304f18378c17c617e30beb85fdc101e0aaf071f821fc1bfe243b1c5d82cb41d8a17e91fddc35245976177f04618fcd43ede0d9b0bcd87e6c1ba60c0b06858222c16ce0b8b05a58272c1e160b3b069d8d414189e17ed1ad58d2ec71d12cbb93998ecea697708311f958d64a717717e905968d4ec189e0ec51e9d8acec102a3b3b999d87dba5677233b199dcc4ec43c9233b948587dba7a77177f0bf68932a6a770ec5109d87dbc6a0a313b90c2834ea42770b35148585f943f3e0dd30bb3822ec188e214b040f82d5414e217a4921dc2cd41dca1f7517ed4c0ee1712326905b4828a25fb70b35064a8245415a60895062782d9c3ede0be9059d82b1418f60d2705968eb6c65b6177f0bf688bcc5d153adb846185dfc65b70aff060083a342eda08ed04ee83684121128db84a98309261b734e51ab54836e166a2f9b041e4bd6e713621e49badc3004166a) (ReplayFast.packedGroup 6 0xa9b2030c5f74ff431f691abb57e8611560a1b27d0c23e4f7421f78abd0cc914163a3b9d23e05ee8678a60800add0c3984193a53c11ae95ce861a926ca107a48f9fa8743080106a48e2fc85420c0b04058396c8d420d0b0475827ac1536175b06da85f743ec60b69053182e2411960b0b0655823e4589a1f78a350c20041e9608ab0bc482e2411f21f7906e089ad285430d4905a58226c67916ca18bf09fc846d020acb28108302c16960b2b0bb583bac2f1208f906da83a8c6d697f2184009ac841a16090b07a5822ac2f120b890fbc82ac44d696b2186a4827ac2eb61f63043488c4c1b697d21840082cd415da782107728c914162a09150bcf85d7cb4420d5d1b4082b2c1d9609cb06058382c1a160b2b06b58242c432a27f93d10c2e642f015a2184ea87dc4562a096b06b58302c1c160b4b059583bac14160db51c5489fe41a4a0e88bc10d2704df8267c11d329c0862fc2084ea810c2b2c18160b2b047c8ed8c3ef16fc1840a85f94109e20db0bcf59f06a5827bc0a3e0dcf04109d7bc1859a820ccfd8263c104275cf065d9a53c19d198d392c7832ecd057a8d39416f60cfb059d836ec16ce0de722e0c5f4c17a60853188c8fbe293830e6139a08213c102a52c13f60cbc2c3ec656c111898fcfc66e956c199ba8302c1656176b1197823e43ef224f51b4054b0610020d4907a48bc2c1d461f631e7a87f3417ba0c0b04188202c2f960eab0bd58396c2f161f8b0bfc8298c1c160d0b04e882f543f0a1f6b04558f23c19d20ca11cda823e2e6830d091d198d394773a7d418bf28379440ea179ea6a0c2cd42ede7581042783c549c8259419a82826ec1b760da7186282c7451314141b7209f906df025e4192d68c312dc832e5b1ae953906cf025f813fc05590614f62dc13520519064b5a28991c759a906107a0a7b04bd835ec688a0b3b075d836ec15ce0a0706738d08417f20df91ca582f4ab0830c011650820f2908320db176685e7c13ca202d0baf5fe06163a35d2afc0c2c745cb56f819a7293e063ef60abb07538c312cf0330c5075382aec3ef634e5058e896b2e7030801059082a32c7030ea907248252413e239a0b6c0ccd0c18014d819f4582002eb035c010772822d417ca1fe50baf85e7c9a024f01073099a041a920d5d05148272c1a163f2ebb40c24747136375ab340c3524166a09530ff08e4a412c20b7f04058282c3f86091d06058382c713639b905c58226c12561fab1bad8f4142fba0e3905e282c7c3ed21f850ff7838142fa14f01bd8099c04ba020b7eb380c7f0c123a2f5abd80c2cd4ba020b7f0fe1824747136375b05e283a8c3fdd5d01862e8f11ada0327ff06a453406166a0aed0bf682a2416fe1fc31e9288f547c4a089304a9887941ba6339f1bad82d9c2ece175504b882f14167608bb0ff78311c50961fa50fb1833e41ab217a31f42570061a920b3506ae822547cfe0aed0bf682dfc3f863d251f7b88f547c4a21e5101a82c7c45fe3bff13ffccbd414513bff859a820f417aa09d11abb82e2c1816096b158a85d7c19fe0e8d0666834341d460b7d0ff7832e4178a0df8917fce4a412c20f0904058282c12160c0b07058342c17160eeb049587eac1ad609cb04d58da046f5a0bd504e8838e41b6a17d10fc2828142ff13e7f86a48c1fc7252080b04858302c1a160b8b044d8272c2fba36810fb48a1fe3f9a17d0983fc35246b7e0a2905658272c18160d0b05c582d2c12163dbf84188833c6aed35bf86a48dafc2fba3a63074d825a41616084b1abb4dafe1a920b690fb48e63a557f0a8d05a64cafe18160e0b044d8356c1e3624bf9fef85f72717f0d490474835a474c520bf9510820027e7f23e106da4bcfe1ac60e2c9b9fc2cd4107a083305b182dec2ef61f7b067d82cec11760abb06dd8319c16ce0d470bc38379c684209d3044982ff4122608250411821cc1d06383f871a87d92507f0b35048a89f7a407f1f730fa94ff7e605e1f6297efc7f0c116d37df8fe18325a4fbf0a3505048e1b257bf379f05a44cf7e166a089505274f77e1812178d1cbb833341a1a318a94efc396414b224a090efc3d0c16f13edf944c88f547dee0c0105a48c52c199a2b35068682c341d52318b046082774181239771fafc244c73dd2f5f9f2f820ca6ebf083d04198278c1bc60dd299afc20f4106609e306f182bfc1d1a39769cafc300416920d3104588d42a7cbf08c7056382cec1d760ae704738d08417a617d304298eb6268bf089305d24917e1636302e9c2fc37e4197208b91df44817e40f20b349fcfc2d9c655608e69bcfc2dec128e21b49dcfc2c4c1a1a086c99cfc2cd4107a095319aa8ba7c1ba60bd30589833d416fa0cb906fc4ba7e18020b49059a820f416ce1767059d822ec16f60b8704a38311c1d520a09121a8239411720cb904128230416fa089314ad835c411b20e750fd24947e65de24d50722896ba623f0b49059a820f4106609e306f185f8c106e080f1cb787d7a783f1fd3065985f6c10760c0b068585e6c7bc23b5317898d98a6fdf0c01041e87fd4101a17bf072f8254c2eda0d27127382c9a73df083d05898c62c16fa0b8d1072833341b760aad079385db265df0b49041e8254c72aa24d5059d82d9c1ba60bd305898d0847df20b7d077383aa4171a08bb050482c9c19d92d6f84bf87f0c1add256f903787e9272df0dd305b382cec16f609470754828d45f31266f860082cd4107a0b19078c832641c9e0ccf07678224c12a63dae9837c348c16e5206f86b8823027f5f083d078988d2a6f5f0c01041e82c641e320ecf1d82827e27b5f38af1557839d41df125af85a482dec13f60ae90754486be16920b3505bd8251c1d520a3505724aabe3ff60a07059d83aec15ce08e71a1083b4a715f0ba514828374a615f0ef91d1c87d927e5f090b1c944bcbe108a17ab06058ecbe18b60d5b066187d8a465f080106a482e2c1696082b0595831ac1dd608311abb8314412a20da90bd4832941d120db5042c83c8471c60d789217c7f4c2fba0b5d19144c0be3fa60af3056e4ff3e1716)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce504a38351c167608bb063382d9c1dce0823184d5232616920b35041994d24b61217950fca8327c18be693104a982024128e0b3b053d82d9c75920af51e4254d26107a083304be8278c1bc60bb3041b821f43f3e1f5f2124994c410123ac904bd835ec1d760dbb05338339c53255e4996a09c924d4927a492d84838fcc4920c4ebd24c2f3cc4920a0eb524c2a54c4920c8eb924c5f7c2f1e6249840a99dc284930b49059a820cc9f120e9d05ce85e741dae0b2f0bef827fc2ffe677106f28357c12a608090fb68349cc1120b26a7c4c20f41066658906be8278c1bc60be30bf182ecc106e0e3f06ff994c4cee217e506f287e7c3ebe08092198596261802083d394483c6419320f1705e785f3c1a5e08af33b885f941bca0ccf07678254c10120ce506a3822ec2ef634e51fda5ca2616920b3504199b424152a17950fca8295c3fbe0c3f33b88379418be095304049a4c4128e0d473044c2cec11760a7b05b383cec154e2ec91a408aa641c914709863b82bdc7d955b09b6848337c137e17bf33b8820542fca0de522e883a3ada1354f116a09cfc4cee217e506f294024189a4409301882cd4107a0dd706de87ef416be0b9f0449829c412a608093898994c42eaa0c49133a829ec1af60a99059d836ec2ef20947067383b64a81309d3063a82b9288131fd30595822ac18160d0b054d8945aa0130d492df88356c3eb608db060582c2c11160acb074d8312c80c20a28adf8cba2c1afe1f573ae85cfc618ae083f3d7858fc6b3e22ec9106d8d204194e0ea7059d82aec14f61f7b3cf8cd394db0159f184dd8d994713549f18fee896141dd609eb06f58302c1a160b0b06cd8db7411561f5b11a983af2f5e33e5304ef973c44b0a0eeb04f58302c1a16080b2fd0573c62fca0de5044f9a74410bd54f196a0903c4111e081512c283bac13d60c0b06858202c8d4140f1b3b8820542fca1f8f070b82c3c11267b70b3b8cb0a4bf6217dcbdb8c2cd4d8e2089b054d83a6c5852344906058342c161617e506f28243c1b3617db045587d6c161e0f0f05aa87d8c12a617a33e388263cd66242b105b385d9c12e20b3b045d8329c188e34810fd282a643eb21779076c8fa12f8e31fdd38e88c0aad8e317dd042e82374bf6257b104c78ba2c1a920d5b046d8302c11160acb06259fe8414515fb18fe98894c783e56d1139455ec618020b490bf283794161e0f0f04a99acc416ce1767047382cec11760ebb069d82dec1a4e0ca7071382b1c690269b1b758831b412e20d7107548af7c11820ba11eef5bac61802083d068682c3416fa08c104268d212b5630d49066482b247d9572b1865382b9c69023d20a158c300416920b35359882d9c2ece0b3b045d834ec16f60d2706538af7c188e0ea91a4083b64146a0a090bbc82a64b6620ced128f85e3412ea256ead98c27741b1d6b31859a8274c1ba61ff3145a58cc611760e26a198c29c418920a7b117082cec2f1a0d270476594c6166a0af51a728a16413a5693184a98202411c9713185a482cd416c6095304048fbb418920a7b04bd835ec16760ebb06dd82dec170e094710d78299c19ce0ea9076c8374c507e17790411835d46ce964318595822ac18160d0b0bed82a6c2eb6242f0fb1580c642960c0105a482cd48ba275d106c885e442f2e0d97054b8254c11263fb505aa82bd411ea09d30bb3822ec1e0e0d2306425d7467ca6099f34e88257a8ba30b57072f83a7cd3a308091f768fed2e3a31fdd054d8342c14362c2abf68c7f7449160ebd0fb18da841b3556d1860582bcc768146d18fee87f4c117a0cbd04718338c15c60ee30799822cc3fae0bf70ffb83abc127e0c7f05ff87ffc147a0d3d0519824cc9a8208792eb093784c6a20aed23a89ed44163a7f21042751d46b6a27b51840a94d42b6a37351058e99544109d7351a1d094d46163a084eb1a8d1e44daa20ee52aa88c912daa3739139288213caaa30d5d32a8c20041a920a2905658272ca0420c0b068582d2c1656176b07758242c1d4608f90fbc836d4594a0d550bc08349419420e88b928c3424af2234e50fbd82aec1d4e348133c885d7cff2236811fe78302c1296096b072d8ded41e6a3c63076a88cb2ff230acb04e58302c1a16090b2bf055e46773a2eccb3c8c254c6e7d479186a483d24bd22419121c89ce46102a0de52b088213a872343a104279c1841a16090b2fd082dfc69020ea706d382aec1b761f7b04dd8d3945d922ecca0c8c3b9487423244af48c2cd48a22084f040a85fb416fe3481065382a9c1d4e09a7059d822ec15760ebb05b38351c13ce1f871a109a244162a09150bcf968842ebd6891a3f095f8418160eab0bd5825ac1cb60b3504199d444562a175f17858254c3ec60ea304e98298c2ff208930489827443f0a0825043983b64707d7511879a8f18c46261f62a288c3424166a0c953f088ee741bca7d410baf87e247dd97e119b2982dfc1dda461106f295846fa82331d0baf51846166a2ecd057a821d469ca0b7b0bbd87dec167608bb055d82d9c1a8e178723f095f84181617cb04b58396c17ba6011178587d8ac0230a631ff68274419d224ad05b88e1b42ebd57e185c582cac6ea547e184058282c18160e0b05c582cac1ab6095b1abb87de43ec617850531537861cc249e1057685f84109e32451b2994d82d3c332d3114952786c6c261e1058e9c082c3c30d490bf08213c7a52080b05058242cc9c20c0b07058342c116a0e79044d8356c3f56095b04d585f743ec61f69053187e141d4617f8b270c352410160a0b06058382c11360d6b0ff585f7411ba0b69067f9ce046f5a175f04a982024b6c23eb505bf56d8669020e8d05538e26419d95361840882dfac6c33d2904058f88414155d61be90961841dca08150bf283794109e179f0baf945841cc20b1d37e054586e4c20b1d1a968b7342fba56611b408d5d41d95566185a4826a474660a711a7283aa41be20c48b930c3524163a6fc11c4d8bb2416fe2c470bee87da46aee1f8b06858286c69e95861b9d08213cb74257a0b830c35243f16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xebf043f832041c7a0b3d052f82a7c765e0c0b0565838ac2f560e39060e96fa4713667011e9288f541b8a339f070f826a46b260a44bbbcc357418020b35041e820cc92f2097d04f18378c2fc60db30faf87e7c123a375f188f82d9c2eaa0b3b1c57944e41a7609593974525e6c2f20dbf048e8dfbac2f30d492f3c824bc84f15e79bb3c971e4f07221e4bb3cc2004166a1fdd06e2989e41c320919049e83cf45e5e0b4eb13cc352484f3304f3e3cdc4e414515c7986a49da04119e7479982789ffaa8f37eb932dc830bc1e7e177f04bf8267c12be4bb9059a8254cd7725bb9290c82f1413de0aa33ddc8302c70b17bb9b89c8f85ab7730a1d1cdc5aee6143a32f6a5dcc7d8c1ab6175b046d8cbd418160d0b04458202c1e960c4b3c5c596e610021fdd20dc8e32c65ea332b044083cf44c4e2d26a0dcc310cf4717eb99fb382cfabd731fdd044d82a6c1d360c0b068582c2c10160acb07a58286c14b6084b0fad87d8c3efa74b9059e968e4198574b98fee9e2e41e7a7a3906615e2e610020d4913918d5dc106234170514582e62eba0b72a05cc3b146b7e0d4917e789ffa9e73089b17e38b0d2ae730c01056683b342f1a34d4ad9cc20043fba0a19070c8293c158a0d78a19cc343449417d39bf1c9d4e46b556d3984ed8e2d4c4717539bf1c8366c2f360c0b068582d2c139675e8a49cc3b14ebb1713987628cbd2a2730b350fb78225466bd7e39843c82b147bc265e8a71cc3d34169a0bc1055085e028c730ac5341c5e8e61d8a2a66ad1cc20043fba0df505fa82532a4730c431843588e61bb60bdb06858222c15360ccb241c5d0e61a922f851e9487da45fc57839878e8dd92b0730d2d341cc230cabd14839baf485f72e0730df92c2082fe2c0730acb04e58302c1a160b4b04858e2a42f1157d9972d91902cfb34d811abb51f6616760ca7186256f6610020d490fee83a041d220991075e8c0cc2fa15dd986a482e2c11362146baeccbf3c60fd55d985969a762cbb30b2b060d93e82f3b338a92350567661e163852b4ecc5fa44b0a65e91d4983baac3b3083d298c9ae6413be0d2d3dac83b6411720cb9069c8307c118a60d9286c8223c17d248990ffd8281c16760ebb06538239c16fa177d230c8302c1dd625850ff295d64113d50d99a729bd62c1b30c01041e82b9c603209e6b7accd084193a3c61390c55d6668420f1304a983b4af6b30b35041e820cc1bf21ffb04038301c140e0b3b045d82aec1d760d3b05c38251c194e0ae7062383d1c12f678590bf483b148cb2342120cc8314c1ca6087305be939a493314659844f92964111e0c9d36c0529662fda1fe10ff2896141dd609eb06f58302c1a160b0b040583d2c10963dbebc2cc2cd41dd208751a728223c1d8a17ed0ff09ee64113e08250ff285d944b0a0b711414827aaf733095304498aabad7337319044782fa4165a48990ffd8281c16760ebb05738239c68420f1d11b085f4c737209132f94526663eaa0d5905d282d941de94199859a820cc555e0d130439838d41dea0ea50fb251a661802083d076c822e419720d39046082df4183e177d05ac83c348c320c0b0775896143fca089f07898348c1805489985fc8f4141bf25219060f83b6411720cb9044f823145f821fe512c2833bc1dd60c0b258cc228c8c3173199a7291462a6330c01041e82dec3ef60b3b055d87fec19760ea71c2f82fe28a33083d250c834ec197609bb059d82aec1b761ffb05b38279c1b4e0df9065c82df4153a2360a30cc7f741b3635211e6083af294330a9d390ccd4b4db015219841e82fe41bf235c906ac832e467814c19840082cd41b8a0bc5060f833bc10623577052883b442f01501985f282794111e089f044882a7441b54fe9859a87f741b8a0bc5060f8d2c419dd5be9acf8887946b923f9f0ffd8e6e416760c530729939a4e5614de9868e8a2aaebd3303b06a4557a610f265e986a487f4cba520aed2d74830a4152a0c57063b8273c179e17df041f838fc1c660b332514927c41dca5cf0ad74dcca45a823ecaa574c2b94e5d30e09046054ba645420a46b174c202412a608ecbe74da4c441b226a0b674c7f7461521fd2ba74c2074567a0d1ab274c38241d720ae4bc74c251c1a8e0b3b045d82d9cd8d150e98fd187d8ac1d30b35064a88592fed32f5f066657da6107a25ad1a408a26471d60a7b04bd835ec688a0b3b075d836ec15ce0ac706738d084199a0bd30ffe8a2e2ead309710bd2555a618020d3b0693823043fe208ecb4b4c2c341ce20ccd063685eb412260a6d1cf7579a61a9e0dcd1885539a6107a0833065382b9c16fa0a930439569a616f61f7b067d82cec15760dbb05b383a9c1bce7468b634c2a9c1dce74699a408c26aa8d30b35043a8d3942ef61f7b045d82aec1a8e17871ee6581a618020b49059a8350416820d31079882ca41bee080f0fc0831041b6e0ab705aa8224c2f4a0847062382cec117617bb073d85d9c77f272b106485e6a6108e17a4acd4c300416920b35041e820cc1b3a179d076b83bdc165e0dbf04ff85ffc2f1e0d9f06af82fbc11260b55053887eb4144e0e27049382cec11760dbb069d8251c194e1767072387e943eb2175905be823041ca617f105dc95022be53083d04198329c15ce0b7d06a9821ca8e5309d306e98d08478563480a594caba43fa57329840087f7414320e191d9e85de2ba5308010fee9b8a414320e1904e7838bc2ef25929b21891022d2530b7b0fbd82cec15760a7b065d8bb2414915e2986ad8ba2adc530b352d58968a41dca0c9516a0928a4cee15a29a38482874f8514a298fe9838cc1666088f040a927c2f8535e49221483a741a5e1fdf04df837fcda114429a81482a54179e0cdf0bef838fce7e1502985a482cd4107a083333b885f941bca5ec905ce85e74165e0dbf04ff85ffc1b3e0d5f04a9820243eda0d27059383c9c167608bb06dd829ec16ce0aa705a38eb2415ea087504e98cfac15ca0f131fd657b261802083d05b1923241e820f19064c85f3c115e09af0bde831f4199e0ecf21248254c1012) (ReplayFast.packedGroup 6 0x6f5505ea827541c3e0a5f048a9ef94cb2a3d050bf0821badeab0b3535aa996542fc2086f2daa82f149f895b55b00a93f12d6ab0b3505ba87dd42f6a0a75044a82c54122a086f054f8297c2fc21f7105ee9565419a209d1070f822fc1d1a320d06da821743fa60d731e7a8302c12d617db071d832cc2ee66b9506f98264c80aa083d069187f3410621f8b068583d2c1d120925063283b64cf2a096305be8343416266bc506665015610660ca7075382cec15760b6704f3896e2cf2b0b4504c38ba5415767594b5cac7f4c2f461f7306b283b64168a0987174a82aec14a67595843385e0aab2b55251abb596563fa6783911ea8bd7cc92a357705c58212c18160b0b0be583b6c2fb60e3b06f5885dccd2b0db5059a87f4c10ba0bdd06b9833a419661f71052f82e4c12a60df30bd18318c4e2a0e1eb24ac3004107a09d1070f822fc1d1a0ccd068682c3416fa318b04609bc561b72096314ea82cec7d09671585e29bf128e2b0ea306aa5ec562fc22fcf3e3c83522962b09133d525cc562fc235bea98ad945415360d0b052d9d4546b7e17e132a25d456102a0a150661594561a9217dd0fb49a452b22b17e11b5f5a456be0a491586059c4561716287ea88ac20f410667ea52fb4829ec1af6344505c682cec1b760b7d05738339c1c2623d8a50add05415ea34e505bd833ec16760dbb05b38379c89c97415841e8c7ac10656415859a831341186086f044a85fa4b7ca6fe53ef258056f7ca0a1d11ea8a264dec96fe587a282314198a0e1f07778a914f7cb0a1d1e9256f961d8a55e4b5f2c2bb42fda0a8f21f28e21c6a0943e5864e9b902fbcb55e5050e8e994151e17ed3fe2557961cc20a1d3352517961802083d35209569412920e4905bd85dec7df21ff1059d822ec137a08c10ffd85fec8dcb0a211af05eb961d320f24ad72c3004194e0da7059d836ec14f609bb04a48392418e230b4a672c7f4c3faa245caa72c5f941bca59a8a272d1704106578e58600829ec12f60b3b075d834ec158e2a38a072c255419657f6586538381cdecb0c01041e837e453be0bf8b3b2cfb2c72527b65840592d9412156b65a3d287d8a96cb0c0b068583c2c1ab6083b044587d8c3f3647a4a6b2cdf7c3ead7565844d8e2d4cd896565844d8326c15360e9b06058382c1a160b0b0565825ac2fd617db05358286c14b61f5b3da25999672ea5a64a332c396c3eb6232cad32c2c74ab496a65854e98fc294cb0b07078382cec11760ca704038c31417f16c658ffd8281c16760ebb069d82dec12f679f0ac32c3004107a0d3b065385e9c11820b7d17a087e3415721782a7d2c20042fa208310490837428f4b1fdd12f987f4ab74b0a7b23ec95902974b1fdd0fe98226c1d360c0b05858366c2fb61f5b12f987d8aab4b5e412b208392412920c0105a482fc43fe228991a5658696180276a5041e5fa96513238eaaf52db3a43ec56ea585638baa48d4976a58bfe8288419b166a58fc18cbda8d4b26ab04a45ea96162620b8ad52c3004107a0ecd056682c341a1a098d06c68af02b94b0c01046382b1c16760ebb069d825ec1c9209490fd08e682914b1fdd044d8302c1b362fcb06818845abe4b17ed26625bc961692083305ca87e5415de2bcb064f5ec962f9e37aead92c2454112a0baea592c256495d1732584e882f543fa60bdd06b999494da4b3c8f1abb82224aa4b287505c55949672520a8914da5e496159609cb06058342c1716090b1c948d5dc10624e250551823ba9c4b0801076889c3aac4b225328e287f4c13960bcb06858222c12160a3b1c94832cc18c64d84ae12c7f4c15960bcb06058222c1ab60a3b20125e0963fa6089b074d8302c161617db0fad90096a28a0cb2bfe2c2cfc3fc27eb8b7e2db7149f8b0ea307775df161a922fcf1b5f828a28f8b0c01069d82eec49696bc584198231c198e0b3b045d82b9cfb8b17e705b9821cadb8b71c505658272c18160d0b05c58242c72525dd913919b402e38b56c528e2c35243fa666c50bee9d314196639690fb48a78aad8b7cc53362c226c15360e9b06058342c1616080b07a58212c725278b8be62c35242fba0b5d310253316a98a5238ba62d4e141a9154c59f9a8e984417d44c586a487f4c9272392904058242c18160d0b07758226c1396083b0bee9ce141a921fd305ae8ff4af68b08010fee82e0414320d19058b82abc1102093d079e94114928a794530229951616a60cc2a2a2c5f5410897945850a8330c3fc27a38a4a2d0114f70a4144a8a2c231418c61f62a0a2c7f4c185e70452622832cc18e60aa304a78cf7c123a289910f297114ed021fe3046787f9412aa08a4ae22ccf7c123a39c4a622c318c169e33df048e8a26443ca0d5d149a8cc14159d7045876287d8aa08b1f832dc2581163fc240b8a022c2cd43fa60f4506e282f143ec60b4f04a782a8c5d317b858ff08aafab70b0a8d378287f8416997385865994e1619ba29e2b1c2dce041c994385840087f741bea0bf507265361681720ee5055a822d4102a0a150ff282f94bd7217dd042e82374ee0a1f830fb18356c2eb608db06058342c1116080b056583d2c14360c4b27828b5bc143a60850fd78393c3ede0b6f0637836bc175e0a6f1a408224c12a60ca71ef49acc2c10b6f050fe182cfcf1715f0584ae8e162de0b1fc3061753c16b47265b8bb82d2c141e5e0bbf390251c1616ce3f9f059d834ec43c94b05b30287ebc1c9e1f6f0637822dc192e086f06b7836bc175e0c0105a4996e414de0953048e8817c51425a6904498bd7c67960dd305b382cec1a4e69b0b302d68141832082f390256816840a0b1706ab9c8161aba747906a458816609e0a28a102c2d2410667bf905ca85e543f2a0a77056f83b7c1a7e0c5f064f996e41bbe0953048e8224cfff338af06e982d9c16760d3b04a38329cb0821f64bdfcc300416920b35277c82d041a620b310798822c41e520d77040785edc1b6e65b90fbb8247412a678e90fb68339411ca0d27065c82ed416763faf3cd453be610020d49059a87f74a8f20c4d3bbc827d4157a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43e4b6f6d5eb418863f3506cd87e6c1816088b05c583c2ce2d949ed858e8c512e3db0bed36b6547b6166a60ed047a833d43f6a0dc5060f85fa4eada0db5280c8217c1802091d144c8254c6a5a21e51cdc82f4c40be7ea505b385d9c111e0b3b045d87f94128e0ba7044f91a64964a09f8b076c2474513221e52d3a8217ca03257d9044782fa41b6a0eeb06059ef9447aa601506fc880d419de0ed9258c8307adadb0b432bd6535b6112a0b34bab6c3bac1bd60c0b05858366c3eb676751b558d482e2db17e926c08a99c9832088f058e887ec51325a75172d896b48bc9466d8bf49a9b42fb95a6da6c0820c2d4db080106a482cd41aba095d1b3183374179a0ea32dec828a418620c17049b821dc12ee0cf704fb85fdc1e020cb7079b82a34178a089504a683984c02957ad86a49d7341dca0ab5075a98eb410525c8d36ba85f72c75b080106a49f4b418620a31071882f242f920c17049b821dc12ee0cf704fb85fdcad5a0c372f5687f84ae595ead8bad8342c1e961fe104c455ab6d55a0de50bf282edcf0ea09b6b556c3cdcc95a0e612b9685d6c11b60d0b04458286c18960f4d0be6820c2c95b43e5064e8c3147c4a0ca7075382cec15760a7b0fbd8d394476a6d8104db82794176d572d8fee87f4c3ec622532996830f4e3a22259212654cb63fba7ed12fc68ff2afa5b542d16a083524b25a692d06e493604101632bf0505564b6e25a692da5d29df342fb9712d86a487f743fa60dc90599918b43ec6522d122f8302c183634f4a316c356c3eb60c0b058582c6c1d363a20a916c5f7411360a9b06058342c1b360a1b1fe583af2a85b1fdd061e92f34e3a22d410bee835243fba1fd33be68372416660afd07a68f5d4183577cdaf828302cbc5167cd8600820f42fea0b77066f9e132979b1fdd057e9360410160a0b06058382c18361feb31c25d7361a921fd304ce835243fa6614d054a83a54132a1f97062b87edc18ee0bcf066f85f7c107e0e3f06e482cccd99a0cc50bf4836d41dd60beb06058222c13362d750bee5b336166a1fdd067783b14f69a088f064a82c74ee9a17af3aa683c8c45e60ebd0fb183c0c1106454d175a5dd36166a0bc51cba8d394ac997b4d85f4836d41dd609eb06058342c10160f4b050d882fc2f12748d05c45d5363f366f0d0445967628a9b0c1b070d8302c1116080b05558e14c3ef1614d87629ce32829b1ffb050382cec1d760b7b04bd9ddd2ac9b3ca53332599363fa60d5b0fad8302c161617db074d832cc11e617dca126c7f743fa6225306598d98c2fb60afd06058306c1e99784d8600820f43fea080d05ab836fc2f7e0a7f2f0683a3abf1b1fdd0fe98306c14360c0b06858366c2fb6175b075e943a41965738d912987f4cf91a0d5b0fad8236c18160b0b044583a2c15960eab06cd85f6c1d360c4b065987f741e460ea3075e93a342fd25674a746c5fe48d1a2b51101585f728d1b0d490fe983b242fd217dd04f987f34179a35c127d25f2362fd22e8aae46c3a6c1616084b2b3a5d2369c720800aa46c302c11160b4b044d82f2c9071688d875885e02911b2a4516c283332a11b080106a4828c41c620d89061b5bc361b361f9b06058222c1e1665d8a386c20cc1dce7dc4ad86c2f1c2f8e0b3b045d829ec2ef634e507245f4361802083d04fa85fd43fea080d04ab825dc3f9e17bf053f83b14bc19710d859d83aec16f6097b3f06cd394eee95e0d859a83254163a780d07748d39416f60b2d059d8231cd81a7b6535fa970341e7e7c0d8fe183332b81b4d811f655b0363f060ccd079f8ddec7e6a3a6126c05e036165a7bf50fc1832fc106654f505bd85dec19f60b3b045d836ec16ce0b2706f391fd6feea3704bdfad09d4e7ea0cbeb5fac31bc97eb3d2932f45cfd6106654f505bd85dec19f60b3b045d836ec14f60a2705938379c1c920949317482dc414e20e5f074f8279412ba76f50bb99bdd410e576f58fee87f4c1966385d0bed87f6c18160e0b06ad835ac3ec60f23075e8220c16060d6504ea887a2a9eb08333bba829ec1cf60b3b045d8349c15ce0e2737ba821ccfeeb0edd042985db2deeb0913042e82eb2eeeb384105a455dd6136e0a553d7251dd61bca17e505db8fed4136d4b7585a583d2c18160d0b06cd85f6c2eb66b64b6bac35241392567505c58312c1816088b058d8236c7fbd49758fe982e2c3f160c0b068585f6c1bb60cb30fb985d4aeceb4fe90fb1559d610020d490748826442fa15a7586a487f4c1b2a1fb730ec85ebac4eb0c1510ef509d656a209cb05e58342c1116179b051d9dad2c8eb0c011810820f2f0eb0c9d34e8561d61a920db5072a82554145227290674501d63fa609d53bda836d419ba40e4bbdac27543ee20ce8b3dac3004107a0b19044c83264126e0bcf0417834bc1d5e09af059a996d41dd20975047a99ad2cb6b51b5077283ad4102a0de505079b2d41d9d51b58bf482cb4ceca55e905078f4a447525e68bb5ac24b48f4a3058b35ac2cb4ceca55e905078f4a469ca23a905bd8353c16760b07069183c12d96b0b350596997a41cc208111e94828bc1016090b07858302c1a16088b06ad820ec3f361f6336749f3a4186a0f4eb39ac39844af547358ff282f94133e095f04498d7247f3e3c16b19acf784102a7d390fcd8a98471514d35855a8205410de17af0bb78293c12de0a6f069699d941a5a08c30bd785dbc149e096f2f92538d61a5a0c11231c558d6962a17d2b31ac2cd4107a0cf505ba9a8d617a617d305298f362a46b1fdd055e8355c15be0ebf0fdf838f4167a0c1d2b6a82cb4a62a4fd506a4823a43faa0bd50bee8226c1d360c0b0585919929fab63d535ea83b94102a1fe504379da04153d6bd5859a9cc5410de08952daa58f56166a1fd305ba9e0e4f7ca23d5376a9fb542fba099b044582fac1b6a09733c128387c406a731504375fb56166a59153b6a5bb56166a08153b6ad9c5410dd56d58ff682cb489aa0ee5045a82a241112783911ea8bd7c12ba64952aca88bd44e514cd598c5834344cf2096d3fb451356166a) (ReplayFast.packedGroup 6 0x4975054f9290c2fa17c23affe837cc14be09930404993a4a8d23d2d05245e08e3fa60bd504e89c4541816094b0be585f6c1c760ce9065982bc418c65ffcabe1c357468020c0b05c59580ab7871fd33ec18302c2f960eab0bd5825ac2fb60e3b065985dcc1aba34011394839a43faa0b35069183a8c1dde17f925c18387c138a7c430fba85ed414ea0e15068a8297c153e5ffd06c985e8cca860b3b0fdd829ec1bf60b0704638289cc986085d27a15930e18020b0d06868a7743ea21fb1042482dc43fe20ce904609290c45820f3aa7a1c33349a8608490bd682dc41cda0ce906689290c1d0e0d87045d836ec1b8e1fc704e6838b29a871fb130d2831c47215654385a4820cc16f60a87057383aa410e61fb10bae9290c19d20b710424839ec11760afb2386829a43fc6085124ba85f4294870d490668825a4168a0ed92a4e5f10e18020b49059a820f410665ae52bbe89eb414f60e7b059d822ec16f60ae7057d8389c1d5208730fd8823542eba0a6931c185d4416fa08c10ff89ce0a970709d112ac5ce0e17a20db923e258e0e1a1a0c9306365f60e166a1fd305c582cac2ed60eeb06ad8276c1d461f63077785e8c1a460d5d2b019dc0c1966777d0fed830ec130a0bd504e88382c16160db50be887eac1b560c5506aa821442ff20a250fc283b6413b20a5f070a820244d420a7b073d82cec1176090705c38251c1e0e0805041290cf419097703859a87f4c2ee60ef3063187dcc1b6a0e1f0ba9821743f9a0c5506aa827143fc60b250be8989d419a20ed93f0189eb414f60e7b059d822ec150e421d23865f80e166a1f750bda91c3445820b44ab01c352414520ecb2e128382c13161fcd27d25c80e125a0ca32201907f495fa1f530bee9993457261f63387e9ddf288071fd304f4837a456a230591a00970941816777d04ed880fabffb0dd52afe5bff617160c4b06058222c1b3617db046d9ad92b7fb090b3cec5aff6180208093494831c414e208c10fa882094190a1765075c82012abfb0d9306f9597f61d8a7cfca2fec2cd418b20b5506d28ac1417f171fd8565825ac526961fdaf9295eb283fb09db06ed8302c1a160a9b2f8285f72adfb488d058683434d1b97afd8476836ec1e4d6afdbe8683a3a95fb0e9b3c1282c2c91fa1f5b0fb15f3f6165a44c4ae7ec3c8c76f16cfd86a487f4c159617db071d89ca41452749d06595a3f619be5c1ca47edfdf43fa570fdae129e094c1fb17dd06ae95672fefb777d057987dcc7dc217dcbbbecf1643fa5577d869d832ec16760abb053d87dec69ca27acb9bec34b4e3d9537db33e83984c2fa0d2d385e942f415da66a50bf49c5f4618a0da706dd826ec6a0a517cb8bed27b4a2fb0c37245e585f62eee17e9059696504131e67650fc1828747ced667d8bf482cb4f37a177727de87e0c87ca098f06ae82cd4143a7be511ea8a264406a091f2c3e82f141d4609eeac3ed8054e072473504f78267c898a0a55244e9e494e64a3280a7ded9d94d77a098eabdecd3949f022e5aa3dec96b4618a289922f25aef618020b4918558f89487ca30c5065383a9c16760abb053d87dec69ca358d31c05e6f6e17a50bd0576986f4186e7e412cce586f6d17a48bca0ded2af4d57a080b048583c2c18160d0b04458356c10761f9b2f525aaf69b026cbca55ec2e2c18960c0b04458366c2fb608db2f525b2f610020d492d3699f641da209d10bc0831444ffd68bd85268ddea917b7b652e065c2f62fda50bdabd687e0c188609431f9a8366c1736179b06058382c1a160c1b044d87fac1396466cb99ec3134165a7d3cb19ed1b941181433d8fda85d92fa7b1fc30bf483734eaba0aed214e8ab3cffb9453d93bd8cd047d95593d865988bd42fb5493dbc1c90c74166a083d041982d8c1bba651d11ea998d4ae720cf5073a82f1416ce17670fb382cec11760abb05738259c2fce0c27045683a347dbe7c0d068682c3463160b7d05d1961941cc608730489982e2ffbb0b35075183c8c194661dd3dee8243c178a6014bdeec7fb476f20a03059a820f4f072431d328e82f1447aa0def05be83a3448f155dd841e87fec140e0b3b075d8329c11ce0b7d05899cac2c3bb76dd059a99d94196e783905e299472edbb0b350fee8243c1b1e0e8d05e299274199a0d0d05869a3741a1e28310fb18356c18160d9b17e583af41db20a031b3c837e2d1bb0c0115228e4e43ff60f3904b182cec7d0a0d3b04e382f1c118209cd05e8838b41ada47c4b5aec3004107a5d5d05fc837e41cb23b2117e0575763ff63679059d9ea72eabb5e5d36e29a572cabb0ae70473821cc122672b0b4aec2cd4143a429d19a78a264ca3a0bc53e0e5797610020d490518838c4bd3a4d9d048e90c74f072739d0bee8217411ba651d059a82d8c1bba08f5073a82f14679623d52b9c93354cc6a0b670bb387d9c167608bb055d8349c10f60afb0613822b41d1a3edf3fb485db4d2d20ead0468829a2e73b0b35054d8342c1e960d8905f287f94d3394d9d861b822748339559d86a4828a44e521f69248a5667687ca0c36b4cec26dc176e5be905e283a8c196d419d972d9ca7416695e9d848e88f3add3b1ffb050382cec1d760ca704738874af53b0d3b06539bd945e023628b94ed5f644b5a0cf5288a50a76112243e4be4ec231c45a66ea4b64ec5da41b694c9d8681828e2e93b1fd51f555527613ca0d64b24ec231c1d8e0b3b06dd834ecfec9489d86a491c7414520acb04e58302c1a160b8b04858e4a46aee4e25041851c763fa609d105ea8e5a4ca4a0cb3066e9b492c63b7839328e50c76118e0ac7059d83aec15ce08e71a10958d2ca3b0c01041e9ef9447aa511d06fc82c348671511d8600820f4f7ca23d505fc837e4fed20b8d06308efa2cc3b0acb04e582f2c18160d0b04458356c2f360a3b35b25087618ea0b44be0ec3a8c121d5c1d86a487f4c152a0e9504ca8365418ae1fb704e782f3c11be083f051f838fc165a4d6d35f687e0c3f8609df2bd682bb42fda088f1e528bf12d7db51ed04ef9b7b415da17ed144c8223c6a0a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8f0bc7943cab6171f6f05b7822dc1ade5df2a985c25fcd415630b84ff8b5bcfcc60d6eae85c2cd4192a5e0b208587dbca17a177f054e87f0c1ba665310673836ec1af627aca085c21e494257e0b846195eb2bc170e612d05821e48c7265e90bbf87e0c153a3fbaad05d42f476356a0b840087f74a1e65df3068083204167a086f05629f7cc167e47f3060a83d0ce346225307309002c151e4de916408fe0a80171fd326c29b4e43ea61f73065985f6ca91a0a3aa3f9da7cc1cc253f3054782054e62a40f2a9f9c2cd4192a0a9d10b25f7cee6e61fd2aef9d57ccaf5a08c33af9c3b14a17955f3876282d4c8be77ef334f99284c14dd69f3859a93b4c1dca0b15064a82454fc657ef38730973cc14de46f333b282874c1d20e0ea379c7e0cc5e60d5d3ab2924e41dca0f1d196758bce166a0e0f1a558c74ab9e765e91ef08366c2f361f9b1ad58302c1a16088b05c58272c1e167438a879c21e41d8a6f72a079d3ce42fba71393be25bdce166a08952db987f0ccee752e310f28247451315b738fe994df4167e7373bcb990e1418360a1b06058342c2fb60a9b0bad85f743ec60af315745e5ce3f066414acb9c20043fba0b81060c828641c320919068c82c5c1c6e0d3706e787f3c125e0f2f055782204127a0f3d0762949cedd660aed26d98293cf0e60e6132f499a94c1d20c0f040a9204af0e70b3505a990ecc181e0ded0bf682054185e4ed3058a824541aba08cf05679c7f418160b2b06358336cb6720c8905528b214102543b3859a832548a664d930617536ce166a087934d982254b66617ed20a08303ad3677eb3060785fb467be0c2f1f1288792fd670b35078a96502dd676b330527972cc1cc20b35044a83b14b2820d5d0607902e43fca08cf338095ccc185d5cb3859a82254b6660ec527998303ce16608f5058e896b4618a43e4b859c2c74af7a5a65058e896b48f7a30c5298c53cce1aba1fe12b99d95942fba28c7197a8b49ab66752e306175acce10f20ac50596904cc181e79330772837942fca0acf04679a994185e45338408960e2f267501307a18b20411860c2f054e984cec1d24ed2a099c2054e0257e33b51982e3c1c1e32450447830dc151e0a17056282cb494256a3386a487f4cc466099d2a19588ce3f2e1fb7046f828fc2f5e0ac5337189612a8670d490fee87f4c87a608bd057183b8c17ae0bf70bb785d7c2f3e0ac5059683574cfa67315051459f4e10020ecb04e5980e41c160d0b0758835ac121639d4a1e9de74c112e0ac50596972342fba6d7505218350cb7b179d3876282cb4c3a60e7704379cc54f62961d3a26283cdca11a5ed385a59cb8c96e94ed396a091d4c10de0a4f044b83cdc2f5e176f048e98b4c17d244d2b169c2cb41d8a64d3226999d943f06431d18a5839bac9a778d32269d7f8c1c1d78d3b3b287e0c3fba083d05b18377447aa33cb218e9e0e4ae726793045683a34cea7284f3fb451d4e3fba1fd305629364c117a0cbd045982f5c17ee0a3305969b54e123a0c01041e82d8c1bba0dcd2ec991b443f066fc12ff18213c863a78390bf083574927223d52b9c8cf2ccf2608ad07469fda4181a0d0d05868c62c16fa08c107109bc54163e0801368082f7413a20bd51abb95654791e3cf50bc582c2418160e0b04058322c3ed6178107288b2943f81679384138309c16760abb057387d9c684272b110e982f4c135a4cd4aec9c2fa4bfc6084ea6c9c2cb41d4664130bf482004dc2641133d4983604123a5e9325ba91a4cc9260b48af49c7e0c7bc20d9b060582d2c9fc64693a009830daf5270801314983a04acea0b8b39719bff2c527080125098340419020eef048e82d24f1266493a7f19484c69017893854785f84117e0e8d2f899c44c7dbe09a93f89c8bd468015f138fc18d20412ba0ca7075382cec15760be70fbd8279c6842731385a482cd43fa608332be1839a479ea0ea90605823542fb60cb30bb98217410e6091318375c44e1a920e6907a4948d282271f970fdb8237c9bc56e13840a837942fca4ee324f19078c9426088f39098227a9427273324d15c84e153a6be2a909c329c1d4e0b3b055d829ec3ef634e504a49a7841c9164138bf49604cffc60c0eac09c20542fc248139d9e96ce2e02717e1205c5404eb2520b78b009d8cd4cec940138bf08908affc70a9d2ff1cd94c942a0b34a7f1ce8cc69ca38acabf1c254c1ba567e3840083524146209312bba5af8e41b659f11a408329c1d4e0b3b055d829ec3ef630daa6f1c96141dd60c0b06cd8f784abb179e3842f8223cd4ca089ea4f1c92ac142e0b9731f88265a83c70c3704db82edc715663f0a771c2a3c153e6a65052f59b8e1dd609eb06058342c1b363de12dfe5cb8e6d823de0a971c2cd4112a1fc33f319958c166a4563047a833d41cea0dc5048e9e0e4863a796304868f724199a0c01041e88f54171a178d10e982df411820b670bb382c4c16b20b3b045d827e417f60afb05d387ee41806339f0616820b44eb16563848e924f28ac7091d318e5e58e10661ffb05038e6e4abba0b3b075d87e4ccab97e6385a4820cc173a179d0fce83acc123a1f7f059a9298c178a5262a531c3a34c4c65263875182fbac4c7649d066682c341a1a6ba332319968c14a62cb8b231c3004107a0b631b3c8ae6416fa0df9055385e84117617c706b38bcfadf470b350666826341b1a6b5d17e082bd4dd3a0bf8b5d1c3004548a39390ffd8258c16760d3b05e38230417a20e2cbad1c3d24ab470d5127d25968e1802083d055c82e0c693208c0a4d1ded9497e971a3b90182bb43fda0a8f0bf482cb41b9a095d045f82cd43fa60833074696f0c15ea087504ba85dd411ea08191a7287fa4aefa0b7b0bbd87dec11f60cfb059d822ec15760ebb06dd87eec14f60b0705f383a1c1a8e178706838379caf860bdd3c118387c8a460c0b06ad8276c3ec6085d3bbe87dcc1a4617730ba9821cc3fc60b72a291c7f4c1066096b0bed838ec196617730fea821ccf84617a30fb98348c1d460eef35fe8297c10ba1fcd05b987f8c1d26) (ReplayFast.packedGroup 6 0x470d16f482b4ab0f709630bc182d14686a0866a83dcdd9447aa33cb36dd82a7c1126097133dd82574897567bb8bb982174a976318b239482d9c2ece0b3b045d82b9c68420d2323865b6ee12aa0a5506a4912ec59ea0b8b0fc58212c18160d0b058585f2c1d5617ab076d85f6c1c760f4b0455837ac2ff2669525c1825a410ba0e1f0744832c41a4a54bb06bc8c62c1db24cbb841e9b16c16f954bb868682c4c18d944bbac9e87f4af17708010fee93cec14320e19048c83464195e7f3b8440824f41e7a5272a79dc2cd43fba1fd33ced8338c15c60ee3069e828cc16fe46d13fad8ec542ebe09151bb2994ec2ede21e52bb5594ee6eca33cb291d85e7c112678e904b89b8ec59ea178b070587dac8e296e3b86008f23c15aa09d505ea821742ebe0b1f06368254cc9d234d4a91dc20041a925fdb3b0d8f23c1816176906b48202c151617eb1abb85e2c1c160a6b04528323417320a7904d085e02bfb70f351e7a8302c101617cb167a85e2c3f160e0b0685829ac1e964ddb159b82004161217713d1082a929bb7080106a4825a415a2688d07445e76ececa095d24ed5a76eb64a0b34a4edc7f7479ea0c0b06cd9b3f4422d7edbad6d82cd2bdb70b35256d965ccbeb60b3f0fbb87d5c82165adb853782254ced54adb85a482cd43fba1fd3057183b8c3fae1ff7075482dec19f60b3b06dd82d9c1bce34212272824542ebe1f711bd69fd6e45ea096aafadc2d24166a59733aad92d6c1aae0d77054f83aa4162a5a68a5add9d948216435b262d58d6e112a7d3ca1adc3a8c12ba0d550bb58302caf55755bbc2d8355cceca4c5b04aa829548216495b859a8325c112a08d711ea88bd43fba083d0fe983aac2f560d9b0bed9b3f42ff20cb3075e92e0c2efa0e9718c582df41e726c5b84b18a65298b71fd33b0d8f23c18161fd51d2c5e16e10026f9b3b0d8302c2fb67f9b068083204bc357f9b8fe9885dc791d6f9b85a482cd43fba1fd3079a8255414aa789b33b28f3d4181617cb071583aac2f56096b06cd85f6c4e526cfd0bfc9f8e41d7a0cb325c185df42ee64e9b0fba82254893608b704c9895529d370c0105a4820f447aa3ef918c582df41d520b8d0598822c4116e0eb7047683ce41a4e08f7059d8258c16ce3c94a24dcc4d41669789b85a482cd41aee0ea905bd85dec3ef60cfb059d822ec15760dbb05b383a1c1d4e0de7331a8d08489ca17b5048a8297c3ee2320d117a87f4c159617cb04b585f6c1c7627292c3a832cc13a21773070f8eee413260df30bd19290abc376a1b3b0d8302cf435761b86a482e2c1dd66c9d0fe85e86e2fb64ce515065a86e1aba7f12a50dc2cd48ea61f75053a82c54122a0a9f052f85f843fa608333df59c44c69020cd304ae8f3d4194e0ea7060582cec157617db05f38279c19661773042e8c1bc10e57beb86a487f4c9dd60f35072a8255414aa0a291a0083b2c1b960bcb06058382c1616088b05c58262c3f560dab051d87f442ff20cb310738374413b20844a775c35241aba0a291a0083b2c18160e0b05c583bac13161fd106da83b541ba17ceba67582cb42fd26a0aa675c2cd415da70eb054785fb4167e58eb844a8f89443ca52e2b875c2cd41e2a5f6b059f9fdae112252e2afb5daf94618a59413bb5d5ef44b59576bb2b193b4aced70d7f29be829baf6d70c01041e827d42fea1ff5040682d5c12ee0b77076f836fc2f7e0a7f0bf4995aecf560aed2085831bc82d60d0930de83cfc11226afca0b5c2cd41d1e67652f9287fb43f060f3f06ae82254fed20e61065f9d1ac10ba095d0bd682eb419620893383587f941d3d746b84198289c1c4e0b3b045d8349c15ce176723fa5c1ae1a9227ff06a495eac18160b8b05a587f4412d20e88abd5db3f4b9f967ab85a9966acc7560e8f2085942f4a2560891079f58eaececa61fd22629d5943f060f3f077282f942fba0f1d046e8dfbab357712b043c942f41e7e1fc333e6913143fca0f1d074f82174199a0893066398cc417597aab841e820cc13c60de32e855caae18020b4904a082e443f220ca906eb820dc3eae4d6530559131417ca0f1d3cb185e5c7a0a5625074b582ae1c2e0a9d22e582574f2c6431d11ea820f411ae0e8d3fb48343416fa0ea3059a820f4152e0bc506fc8260c1e720e97245285f7411ba3f5f07168f0a47989692b859a82f147eb1712ba085944aea17a0c970fb7831bc16de08b706b7917caec570b49041982aa4172a17950fca8215414ae0a77076f830fc1a7e0d2905599d0ac98574a130fd75d0ae166a0879044a942f41bbe1fc339e58879411220911069d8323c167644c5042387f9417ca0f1d064f8317c1126345f323a8394cfff173cbaae582474898a43cb8ff282f94193e0c5f04498254cfff155cb864782a74d39545cb865192e94cc3a60fcb4e5c2cd41b9a44cb05ef83a34d5960af5047a98e2c94960bf9058683434b54a1ffb059d9f92ad5975ae535c59f034107a0b0d068682df4171a0a53056691d2c16767e4b05ef5132e107a4b4b2d729b12c161a0d0d05be82e3414a60bdf23a582cecfc9655692d5282ab4759d474b853d82d9c12920dad06e952d2e166a0b63057a823d47a364a4b05ef83a34b54a7c0d058683434fc960b3b0fdd837ec160e0e670fa882b641b460c84bf25c3004107a0d3b06538230416fa1ff1055c8294c8f8a0a2d1f425292e107a08c7056382cec1d760ca704739a8d2d8975ae528259f034158e0ec72e5283aec1b7608e70703998d41bf1504b8600820f42f1a0b8d05be82d64162608c13c72834ec1c920b3b05b6888a2d7170ec72e52836ec1c0e09f8b1c5c2cd415ea08f505fc8381c6d526e9cbac5c3a3cae15558b860082cd4107a0b19078c83c5c166e17cf0597822bc135e4c8b3645821e4a17a0a2f29458283c1e2a1fc3054e827e43ff6710d050354a2e166a6765226287e0c112a408ab645d284c1c9d4c8b87309922cb9e60e4eb245c21e4a17a0a2f04488283cceca44c50fc183b9481171fe505f283c744cdd6f0b8fbb835fc2efe530aab85c313c146e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81060c828641c320919068c82c5c1c6e0d3704e78373c3f9e092f07979635e155e7f3ab46bdb55c152a0c570fdb831dc179e08df066f85f7c107e0e3f23ab99d5ed1fa17aea3abd60e4fc7209df06cd8302c1dd625850772820541bca17e53cf15b55e10020d49214b8360418620c17049b821dc12ee0cf704fb85fdc12020f01046483b24d52e0c37234b821e4166a0c95392b82bb4153a7e0b0bbb5c95ef12e17771dbd9ee5c4b261fd10fee97a5c1a160a2b0455839ac10360a1b0bcd823e43ef24f9733f183664d3a20ebd0fec82eda9f2f539715c0837441ab60c0b07455ee5e8eea0de51a7282edccf223a32a9cbd765c505a09b734e882edabb2f5e970685828ac1156081b050d85e6c11f21f7915c085e641ab637dd060582f641d160dd0af4bc362c2eb6083b06e887d8c18c64b28a34bc2cd41e6e0f1524635aa5e166a0d09314b9a31c1e6d6297af698af3a852f6897224b5f25e1e724cbaae4bc20cc1b66080f3d558313cc3fa4ae6a24bc3574da01789786268e3949b25689786a4839a41e92491704fa8355c1aee082f056f83afc177e087f3e759a82c10de0aed3a8b9ce9c16a66247040a837942fca0a8f052f9a744153d7517859a827b41dda0ded059f82a3c192a6132a48bc3004169279e70720825041b2217910454832a41bae083705a99685c92ce7c16ad0bc2bb4bbb20c0b06cd9f8e4a17a0f1d0fab5f05e195a6247240b9329c3eae7de7043c87f0c11220e1732f399d92902f0b3531f3960e46ef670bd064b8852c1c2e0a9720de82f141d2e24a50bcb827941b2e0b55062c92994160963e78fab9779cfbcf410b064b5779e10f21fc339559979cceca74e8b2f3c25741d46495abcf3c20f41066536706be8278c1bc617e304d9836cc1766080f2b739ce9ce5cd56e785769776418160d9b3f1c942f495cf0f1d0bbf5cb9ec5ce410b0fb758b9e10f20b5305a482cd4195a62472db399f1c2efe1fc31baf82d9c2ece0ce7059d822ec1b760b7b0623835ec1d527b67062787f943f3e17553ab45ed9eca6221c8adb3c95ec3f061fc3245e85dfaa6cf0b4904199bb1cf6d64fa705ca85e543f2a0a77061f82d4cec560aed38b39259e1dca70c6b8b3d30ac166a606707768ddec2fda214b06479891c15de41bd05e28287cc8ce3505069d83cec167608bb04238351cd2620c5f04f28327c14e26f24b233c929418be09e5064f829c4579645fd23ec8211ac0cf0ddf0fe1832b4c48e43cb3a7453e9e974e0aed2eec8302c1b367e39285e82474de154ba7a9d39ce9e1dca74c6a9d3dd31c18020b4905a99929c1a620b31079883ca41bee51a7045b9f8e4102a17e512a4981a2a34f08793a539729c146e67650ff282f943f06377b06db85edc3eee083d3c7488f54679609531caf833941a1a294aae53c29245e364ca79bbd8fb2ae94f0a7b23ec8fd32c94f0b4904199a49c1b3a179d04ff9149c1ade5f270bc799f1ca70d5f27841e99d943fca0be50fc18ddec1b3e0d5f04bf98c2c112621e5069d826ec16760dbb051382d9c1b4e0bad06e98343454594527bf1c820544a9254e4b493c20f4106663c706118288c12461fbd27139042c16dd4e27859a821e4e84e1f8f33b287f9417ca1f831bbd82e7c16be7edb044983a8c2fde0bc5238295f8ae84f57c70fe1822445fc20b35060282f148f8e0b9f04f282d7c12a608093632951a46f1208b906fc55f1e1afe67c7b0de942f28f8f0b3505aa8224c14e20c590fd294ba4720163c7b5059171cdb8e087929be5b71e9a6a61bd05378263ca20e55e8a2e3c3134e38e08792af497b1c8ea571c7b99e93b4c53a60e0f33b297b1e3f063dceb763c3004166a083d058c83c64166e17cf0597822bcab160aed2085986f41c9e0a2f229e9c31c112a54c6ba63c2d4ce18d54c78fe19851c141e1fe505f2899bad18f08952463dccf4a6f970c7865692d1c15da0c9d1adf8323c1d1e178f06078213c189e0e17051b8283c3f1e6a0aa5a3d0d1c1e5e0bbf0fff9b11a868f0c01059a820f43fa66247060c82c641e320c99041783abc82160e4f044a9b91ce70d614785a487f0c112236e504fc5b91e166a67650fc19491c15aa09d505ea83b3c1e9e095306e28c2baa48f500724ed5891ee88e0dcf056f824fcd88f1fd33ced9ce1ae88f0c01041e97e1c13ea17f50ffa8203416ae0b770fe7836fc18fe0a7f32b557e1e870e092f075f82ffc970e35bf0bf699d9412ba6a87167a52e1e3fa6738787399ac1aa70f097f104d98c2a870f083d04199541c11c609e306f185f8c106e080f0557821fc166a628733b297c943f06673504ae9aa1c3fa2083104e89042c16a21f6f1af48225463716a8785c58302c1b367e392bd558a1e1a920b350fe98313c192a65313583835cc14e650073b0d82b5413aa1769060587d7c6aee086b3498820242f161fc504a38382c73da0b3b0fcf829ec75916b07a98387f4415a25806a983c2e2c3f16084b06058342c16160d1b074d9481aaa0f4007208387f5c3fee3245042791b447ca651078fc199a9474c941078fe9965cc59ea0b8b0fc58212c18160d0b05858286c1a360e9b3e03839cca40f27290bee986f410397c07840087f741bea0bf506ab835dcf9d66a0b1082821bab00f08011e7a8302c101630faa803c7f4c1ae62a0ca003c2004169235bf0bf696bec3f0646d12cb999d941aae0d77068083204167e5e1b1a4083154194e0ea704d382cec15760ebb04ae8211c16ce0be70fbd8279c3f0e0ea91a1093bec153e0a55398983bba9df70b35058a8224c12e217a5146d91ca2b5f70dcd040082d24166a1fdd2f6d838a4125278bb055e87efc1a020c81059e82cfc99d6086f2f0d822fc18aa0f350746941ec16ea1f750bda82c54122a0a9f052f8255414aa1f710777912ec2ee60cdd2aca8334413a20e1f042e88bd4107a083304b5838ecf4f6099305298234c1be626e90bd183b6494867e030743822ec154e0ee705be8268c10e57a7ba02a87f34107a08310fc58342c1e960e8906918249418ca0ed92c3d82df41626) (ReplayFast.packedGroup 6 0x6a1f04fa8355c1aee082f056f83afc10fe6faf04375a87ed6de4faf05769d07c1c9e1f6f064b99ebc1cc20ec5346b5d07e1a920b35044a83b141aba68d733b2839841e120a891c94825843f060a0b04858382c1a161fcb0495835ac1396083b0514839a491de7b6b26f787d5c2efe1f7736f7c25fcced54def860082cd4107a083339778378c17c6080f1baf82bfc16ce08e707469339416760ebb2a37831ec1a4e0a07078f823b41b8a3d051f5482422e5df0b49041e9cd3c8bee0ca9046b88f541d1a7f6906869339463160b7d2a379f25c1d2d48ef860087f74107a734f058c83c64165e09af3d92827e413aa39b92a378264c993a0d64b5b7c2d24166a0aa9052b829dc2f9e0edf069f87ebc1bbe08950fe183524166a0ec506ae9a35cec560e6107848e4a415da0a0b04858382c1a160bdf0fe58272c10760e8d0514989bc1b8a0a1f05ea951bac4df734f06e693394a8de0a1f2b7e83a8c15dd546f84e88acdac8df622f0bf69a0bc15be57aeb437dcd3c13ea0d5706bb820bc15be0ebf043f9bebe99d642aea7d7daebc1d8a558aabd7c3b14ec5567afb9a783b1498ee4f36add7c245cb2e56bafb4d782a44102e0957066b85f5c2eae0ec539a7996bc112e552f2971596be10f2734f05a9954bcd3e569af86a4952bc10f20ac53db590abcc55e0ec9061b82054a11a0b4b07a58302c1a160b1b06cd82a6c2eb63de1125f58abe16a6712aa157dcd3c1aae0e7706bb83afc10fe6a0aaa57dcd3cc15e09f506ab839dc1aee0ebf043f943cc10dd60af87629edace45e672f060b8325c9ada552f395559cbe166a734f251794cbc18620cf70bfb98d6aa65f0b353ac5822543f86652f077b85ffcc616552f873093cdaca5f734f3b179bdccb92e67351baf997f411ce0be5075d87d7c140e3d052b1283c7aec5f0c0105a49cd3c1a620b3104588203cf76d4a2f879b96c2ae45f1f570bbb9bc2ac45f0c4d2117cb504c39e502f341799b3c1c1e086f052783cdc112e17af30fe5a0be18320bcf04179d7caa05f0ac52be7830641a2e093705e7820bcc0260a0eabe7dcd3c879e09f5072b8355c1cee0d77046f83afc10fe7df2a1e7c20043fba734f3f05828641c320919068c8245c162e0e37069b8273c3f9e51cf84979635ac39f17ed050b830dc151e0a0f33678383c158a4532b367c21e4c99e4acf0bf68385c819d4acf8fee9cd3c919e09f5055e8395c1aae0e7706bb83afc10fe7ceab267c7e5c18ee0cdf0bef83b14b83948cf84009833c150275f2b067d65ccebe540cf859a9cd3c2fda0a17062783a3c181e0a8f0447828dc2f1e0895076294df2e69f083d0419829f41cfa0a2307118248c2f661fb304eb8375c13ee0df70797820fc177e0eff0fff82cb41d8a17e9332783134ec9d4e4fa71a9c2f2ec9f7737040895f1acc9f0d7f059a82d4ca89e67650fc190a5c6c723929073082dbc10160a0b048582254cf1d544f859a87e3c192a0a9d214b83984c09e3d291b1c9ed92c09f0b6f0fe19c03c11fe468f06cd82e6c2f36678f86058382c1a160b8b04c587eac127609cb04d5820ec1a920b350fee87f4c2ec60ea3065183c8c2fde17f906598ede4178a0d030481915141a3e22e905af837541be60cdd2ad1828a28d1f1fdd26478226c1d360c0b05858212c1d460ca3079183af41a064e0ea647d643c10160a0b04858302c1c160d0b077587eac127609cb04d5820ec1a920b350fee87f4c2ec60ea3065183c8c2fde17f9065983af4178a0d0323e391514173e0d1f117482d7c1baa09e51f55836d419ba39d2ac87c32b43fba7c9d065183c8c1d7a460f05c58302c1aba6cfca707c35241d166cfd17e59d68a8c1f0801060083a34aefa7c0d0586823041c421ff10bc096c341ca217d10668838b411ba17dd06ae82074d9fa0c0b048d5c03ec01e0cad37fb5803e1b360c0b048d83174f7ed6ff7a3fb8302c2fb645cb15429ad928fef091b3dfbc20748b955bf7ae7b917dc18620cf73efb969dc3fc248f6befbc2cd410f217e10408830dc2eee0c952769517de85ee08790bf0820447a52080b060583bacddee0c770ffb9042addef1fd32d7b822cc17fe0a3305bf8c914daa55af7a57b85f7c82154af7a5098277c4b0a0ee5276950bdeb4ee1fe137bb573de1802083d0bfa87fd4101a097705bb8337c1b7e0c7f32b5523de1a926f77061882f2419ee0bf7234b830dadeef0b49059a936041016090b07858302c1a16088b06ad820ec3f3649770794831dc3fee08b71f9a95eb4112a5ea51ea882bb46bd26977add28efe292ef4e771f9a95eb4fcee17df245e5f9dedcee17af245e5b9deb83a61bca73bc2ffc8da2176f04278c9143f0643e4ad3bd09dc98ee1ff7063f82dfca5c6176ea13bc30c412ee1777297183cda98ef0c01041e9c1dc2fea1ff5040682ddc19be0dbf32b55c1de18020b49059a9a6dc1a620b31045883ca43eee08b717ef82254f76f0b35041e83c7447aa33cb1dcf82df4631655b705c687fcc11da317714e5556de107a0b7d18c582e34f5fa20e4b4dbdc6dc2fbe6756b8dbc2cd4bd6e08952971825fc918d5eb786a482cd43fba1fd306b7829bc9da60ee5058a9a76c192a0daf07078357472520961067099d9410160a0b04858b80418160e0b0685827541dd61fcb049d820ec1b6a407504aa87da4596d4f3796a09dcde10020d493a1b82a041d020a910fe48205c1a2e085704ab8335c13ae0bd70beb838041602567505c585e2c3f160c4b06058382c1a16088b0bf58366c185608ab050d8236cd46e1757059a928dc123a58eb044b5a8de7e6a3f80a51bc80a47bc22b8112c985d5c1dca08150bf28379493c57437859a87f743fa67ad7045e832f411c608b30feb82fdc3fee0eaf049f831fc17fe1fff069e828cc126646d10fc19a75c10f208c307a182dfcdbae0c95054e983a48ea56dd7842783574102a307f0576837b4da020e6925a35a75e2ede0b35044a9bb5c109e5ed733b982dfabdaf17ed1f235bb5e8dae0c4d058e99a945cb64840a36bdfdac16fd7ad7840087f74d1ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5e3f3b3f820043fba734f05c0828641c320919068c8245c1c6e0d3704e7838bca39d767fa79b83984a4fe0b53072b839dc11be0abf278f82a3aa4ff0b53383f971fc5a82787eae3fdcd3c2fae0a170bab93cdca5c617e1044b5e1fed0fe0e3f2baf5a1fecc7e17f72e9f5c1fe18620817063b82bdc9e3e0a36afdfd6efc102e0d3706bb82bdc101e0ec50bf49b8fab77f0b35041e820cc16a60c95325f8278c1bc60db30beb85fdc155e0e3f043f837fc10fa0ec50bf482cb49e6e7aab073082bb4ca62563f060087dbcbdbe1fc31baf82d9c11ce0ce7059d83aec1b760d3b05bd82fec140e0d7b07249b60412921ff1319e592fe1d8a48bf071785fa4165a4f5ea45fdb4fcc17e2d412b9f582fed27e17e9059693cdc10220e6130ef82cfaae7f0b2d06a4974fc3f9217e9279b83984c3be6adf0bab8225c827e50bcae9fc5fa4f27d6d3f874e8335c1d7e0ec50bf482cb4f27f68d7073095d7ad27f734f072b839dc11be0abf3f1f504fe15da675ebf1fdf3ac10dd5e3f8696988badc7f0b2d346b83984debd563f85969042acc7f734f05969edacd1ae4f1f07308313c8bed523f8600820f418320b19078c8345c1e2e0937059b82f3c105e0b2f37ef8393ccf6a3de10fcd8222c1e16092d1e9493cdadfbf087928ef935b4166a0b2d279b9562c1cc20aed36ef823d4fbbe0a0f0ff69047afbbf1fc320a6827e2dbbf0af90ffd8281c16760ebb05bd825ec93be4f1f38ef5277e3fda71dfbf068283aa3bf66df05175877ee69e0c4d297193b4abdbf64df236f99b7c3eae177f36f759b7e1a5a67c6a36fc377ce1be0d2d27275ab7e158a42df0bab834b410224f36a16fde37c182e08770bfb85ddc1a5a737d2baf5937e1e7e0d2d3db55e37e91be4e3506ef9837a91bf60df386fc377c1a5a4d9eb06fc2cb48a661f570bbf9bd7e16a6575ea7afc245c139e5972abafdcd3ccabd675f85a49cd3c10f2465f061882ca4102e0d37063b835dc15ee0b53059693c7c873e0f4532afd6fdcd1ad455f841e9cd3c118e0ac7076382cec1d760dbb065382b9c11ce0e071a10837e4d25621f905e95197eb8be0a95042b821dc1b9e0adf0fef82d4c165a4f1f26cf5717ee69e0b5329719be7c618a0b2d16a09cd3c1d8a4f37326796ebcd73e734f066b85d5ceed6622eb7cfdcd3c1d8a0b2d279b8b504c99e5baf25cf9ae7ed0de5bf6a5cfdcd3c19ae175727f1988ba873f0b4939a783ca4d2ee08b6a6cfc2d24166a0833055482e5410aa0a57053b83b7c1a7e0d2905598323c192a57af05769ea7c1d8a4c2b0fe1986f41bbd7a9f859a9cd3c1b9a0ec53b15986f41bbe611f075182bbc82161faf05e299274b13d649f86cd85f6c2eb65ea4ac4fdcd3c17be5aa537d183434161a08cd39a79132c47d27e4aa78fc3424823e0879056282054d63e0adf398f5ac7ec45e6d1f398fd9d947bc21f9b044583c2c715268d6b68fc2004e69e09f506ab835dc105e0ebf043f8340419020b3f250d9847e1cc268d6a08fdcd3cc8de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf401fc0082a5410ae087706e782b7c3fbe093f398f7e00750020d2f075783b142fd2523ed400c3004169268ff05208250415220ca9060b82c5c18ae0d57056b87f5c106e0ec50bf482cb49e6e0e6139ff87d5c845e2c812c7f5cffe189a4cff070b82cd416a60c95054e958fc166a083d39a78325ce55637df046b83a3485fe0ea3054b82f148abe0ccd06569e58c47aa0d0d040e837e416fa091b068d83ce418160d0b324f83a5a85ff1fdd041e9cd3c47aa6752a67fc34242fc26baf064b82bb43fda741eac7fdab7cbdbd68ffb7bf8255c3f9e0cdf04df831fc1d8a0b2d3db55bdfe3fba1fd339a7975fc117a0cbd047183ccc17ae0ec50bf482cb49e6e0e6105a996fdabaff5fbf076282cb42fd2) (ReplayFast.packedGroup 2 0x1d8ac1010bf482cd5f002b101044a87ebb62030b357c0083254191e0b2d7a0070407f00217e9059693cdc1cc286010fd7bd005f0020a95042b821dc1b9e17cf056f87f7c127e4d9ec300c2d241066734f7c0082aa4152a0b950bca87e5410aa0857052b821dc14ee0dcf0be782b7c1dbe1fdf049f834fc1a520ab333af82bb4e855))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h77, h78, h86, h93, h97, h106, h109, h113, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ff81ffa07fd0dfe05fe80ff61dfc0dfd02fe827f007f70f7e077e81bf435f815fb017e0e7e833f409f811fbc01f83d9a0ecd03660d6682b3602cc1ccd06668133023370fbe07be81df436f8019b0fa607a681d34369816fbe037c0b4d01a68753035340a9b04a600a6879341c980c9b8293009343afa0d7c1c4d831301134109a004c1f8de0f8c078d0dc682e300e36057c097d0ec683630163704c600c687a341d180d1b0d460546805f43cf8051bf0e460646812341118011a1f0d83c301c341cfa067c1b0dc1618061a1d0d06860d3ec0a18121a010d053e013ef0e3e0f06831f41c180c1b05060106870341818081b8203011f4001a087c1ff583fd01fd400fa1fbc1bf5f05fa01fa877d41be80bea09f583ef007d43dea0ef406f5c35e815ea02f503de0ddec39e819ea04f5047a007af0fba07ba81dd436e816eb05de01de876f406e83aeb835d015d412ea01741e75839d019d434ea0a740275fc38e818ea0475043a003a87ed60fb407b50dda82ed00ed70eda06de836d40b68136b00da0f5a83ad40d68356bc1568056a1cb5065a025ac1168016a1f35079a039ae1b340b35019a874d016f609bc01bd069a814d024d7c02683c6a0e35031a051a808d61c340c35021a820d000d70fea07ea86f5417a807ab0eea06ea8175413a803abc3da81daa06d50d6a056ac05a839aa0cd5026a046ae1ebc0ebd035e803507d560f5407550daa82d500d57e1d540d5502aa8255005543cab072a032a8295404a838ab83150115410aa00541f9583e501e54372a1abc0abde0b9402bd01ca8765036561cbc059504ca806507a57074a034a86a541528392b024a044a802543e281e2be07140cbd0d8a82c500c543a2b068a028a824540978022b8785038540c2a0a140215870501054102a08bc00bde1f3c0f3d039e83f901f961be40be50d9e80f902cf7019e0ef2874f41bc80bcb04f200f287b941dc80dcbfc35c81a7a0ae50e72067281396053c08e5007287d903d9703b2049e86d9416c806cb0eb206b28159412c802cbc02783cca1e3d071e073281996063c1a65051e829907197063202328219400c83f4b07d203d2808f43878187be1ba40ba501d2810f020f4007b0ed20fee83f740fb81b4b81690269437ba01a41ea583a901a94354a0aa402a5e1ca40ca502528229002961f240f25039286c902c9705ee0192874941a480a4b04920092878941c480c4bf01ee0eee837740bb813ba0a25808903094084a08240025c3f881f8a07c50de205e2c07883b8a01dd0f6e076ef036e06e286b740b8815bb016e0e6e8337409b811bb8071003743d8a0ec406c586b107d741eba075c0ac5f01620e6286d741988098a08c5803103d1416ba035c1b45c1688068a1d4506a20eaec1ab80a8a094500a20f22f02ae07228191412b8148b0e220622811141088008b87e103e140f0a1b840b8580e1076141b0a09840185fc3d081d0a06850d4200ae82a161e5c02850e428321012170442004287c141e080e0b0d82058280c141cb80cbbc14b83a0a0d0502820482c020804ba1e0507020302e0a0402050e02830101016080400050ffc83fe01fe7c37f017f203f90efc06fc817e609f801f90f7c871703be7037c0d7c82be405f039f3067c062e8117401f03ef3c1ef00ef21b7905bc01bcc3af01af2057904bc00bce1e780e79033c869e029e6085c005d0fce831e03e77e0478079d043c801e07ee41f7303dc0ddc82ee407703b73836e06e74137201b81eb981ae06ae4157202b81cb9e0cb804b905ce802e07ce60f3807390d9c82ce00ce701ce0e9c834e40a701273009c0f1c876740c701473e02381c39061c810e020e4007306ce02ce8267403383d3b86f600f641bb205d809d9807607b641db206d81ad9e0ad802d90e6c83360136608d800d90fac83d601d670dac05ac80d643ab01ab302ac04ac805641d383cb3fe0e580a59034e86a707164153b062c022c8216400b03f3383e601e6437320b980399876603664053a05980999e01981e990e4e83a601a643533054c014c87264193009338226002643e320f18071986c602c6406321d180d19f028c048c804643c301c32061982860086438320c180419c103000321fe9064e07f4c0fd037d20be901f40ef4f06f4024e8227401380bd30f74077486ba415d005d3873a033a409d208e800e987da03da40ed21b680b69f80da075a41ad20568096900b4c3cd01cd206690d340534e02681c690634811a07c760868006907d486ea02ea780ea076a41b5205a801a983c701c741d521b1c0b1dc06383a3a0d1d0354028ec3550155202a90e540254f8247004743c3a0e1c061d050ec0438383a0c1d020e0054e1f28081d000e87fb074a60d28052907f681fb06fb782fb00fb402521e280e29818a028a404521c281dedc18501bda05ed02140414c00503f920fc903e40de4fe09ec0bc900f687bb03bb43b9306e402e481bb435d8139382bb00bb439da06c81ac982b2033b405921cc80cc9e04c808c9006487d203d2607481b4905a480d20752706a402a48252402903c93072403248292404903893e04ec0c49047681120212400930fc407c481e243710171380e2076241b1205880989806207a241d1206881a89e0a8802890e448322003b61f6c0f6d02448222002270f84078481c2436101613018403b6874241a100a13f04840084878241c100c120a0986db07024181204080b6dc101000121ff107f803f8c37e017e203f10ef806f8f02f801b6827c43ad803e30f78077881bc435e015e3835b015b412da02f0016d873c033c409e208f01e6df07360078819b434d83ee20f7181dc06dc406e205700971c02e03ce20e7103380d38c14e004e21c7106380238f0438003887ec414d81f63013603d886ec417600763876c071b41b6205b009b1831b011b410da1eb00eb1fe06b01ab1055880ac072c400db06580fd6812c401603e6383eb03cc40e621b300b3180cc074c41a6207ac1bade0bac03ad0298824c004c61e300e310318876b010c7041806d6800c43fa01fa303e80de882f4407a03ba3e0dd005d104e8807407b441da3036802d6826b435a015a380b40734419a204d008d1803407d44035a0f500751e1b500b5101a88754035460550095100a887ab03ab70f2807288194414a004a30e2806288114410a000a3f0fc807c881e443720172206ad80e406ab43b220d900591c132003221e9107480348c1558055a1a9105480148f0e48064881244112001230f880e5683c4419580e2386c402c4406221d100d118144004443c220e100611f02560456802b4042038220c1181040204400221fe00fe1c3e580fc21be105f001f0c3bc01e5a0de102f004f0f00f00f7083b840dc035c30570039680b8439c019c381380238401c21f600f6186cb01d8436c203601d61fc1ac00ac20961059600b0879860e600661053080980718702300430801843f401f43019603d086e8417400743c3b401b4205a104d000d0c3d401d421d2d03500696e052c1aa1055080a8072860ca004a10450802807c87c1e400e421b2105900496804b603201e2d0e9083480148704900090838841c580c5b05160116870b438400843c104000421fc107e003e0c3780185a0bc101e00ee0e0dc005c104e0807007b060ec006c10d6082b000b07e1cc00cc102608230003043e8307a003a086d04168006838750035040a82094001418790039040c820a40042de02401c41041683100110608400041001687e003e0703c00dc087f341700070307e60ec0836040f98379be05800bcd04c0806007a041d0301e6034086a043b981b9b817302a0405021c800c8181200220401021f000f01e07000b0104e680c0074060d000501048080400780707000300828040400039b0e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33a98600827545e1216191fe482bdc4c520bcf1254879942eca0d650f778787c3f320b95048e835043ff21ef106da82e2249531f8904ea8a9246e220db919b88322c2d160bd10be885ccc15661751117887fcc2f9609c90b9487e442c6a2f51052a829bc6c531e4505c2498a61802084904ea835143d320be50ffc8a4441a820cb50f14833c42c3a0b889fe4c3004109209d518a482f3c1a8a16990f4c87fe452221eef06a087c543c521f650490826a44592173304b982f442ea22ad1065f48b2610021f89059987fcc2c960d8104e485cc43f2217d106b982dcc2ee608b3055987acc16961df30fe585b14161216350f9285d1262930ce515248dc441b720c8b0b9987fcc7be12a49840087e2411d60aeb0b7585ccc15660db304b98322c181609b305e885f44157222f10650827243f220d809ec4c30041ac208e91238832bc5612173304b982f442fa217510bc888b442f0e0c47052d8236c18b60a470f7d8bc243f820d41043085f34197d2f099a68827526e130c010688858441a812b0986008212413aa1ff304758d9c4179e37111ef882bdc1a22161106a08316c12b60a5b06ad878ec2f0e08bb116885e4412a217d10f148cdc419d21e650bb2835943dde1e1f05788247447e3087104c44f7c63f120ce519b882f442fa21791116885e1c188e0a5b046d85cec3df622f11978c7ca4139122f184248275413520cd10f14829bc3c8a29109878c237416d6176b055987acc2d16091b14b84adc61b5209c899b8c237416e61f730559836cc2d160d1b14b8c26e41b7209230f7e87ef41879367186008784416220d41062d8296c2f0e2c71847a8d1c6153a0acc9238c300419f231311b5882f3c3c220b1106a08316c14b617db0bc38e6c445a13db185e885f443ea2085106c04e6c610920d510b54823d415993eb18b4e8bac614ba0c529b58c20043f123711185885ccc16661ff30f4d88e441a360db31458c7dcc586130b1846e825cc19160a1b0be88248c2e861ef9061e87bf43d713d31941885ccc12e60c8b0be887be41b713131840087e2411d60aeb0b7585ccc15660db304b98302c13662c3185e885f4410a20c511e884a0c6100208dd0599823ac3d3623910f0d82acc2d160db904dc824641a320d81066c830f273a3096b0bb585ccc3d6608eb0f4d8246c4da3371111c84eb4611f629109568c58342f9932d1860685f3245a308f50f664f34615ea0d409668c2ed4112534d18402822d42ff138d18f4c835e251a309230ba187d0c6ca13f5184b985f425ea30801064585a2c2e660ab3059982dcc1b0208d105e84d54612e61f730b99836cc3d360d1b11c84f94617861743061e4d94611ba0c9305e185f0c64a30c3d062982bac58a30ab306cd4d1463f120b690bb48272250a31ff306058282c2e660ab306d98286c15d6179b11c84ce463e860c5291c8c2374192609230ba187d0c73230c3d0ee18314a63230c690b2e48646133a0c529f48c5a2c5d230ab305b985f424d2309a11b804ea4672221e1a9548c3034197d32918b998772a45231f890ff98262c139217790628857e43ba2084b0459835ca5e230a510ee84dc4611ba0d031a304ec4613aa0d790f3c825143e713d1184e487d441b01351185b58304c72230ab3054d4a446422209d49888c2acc16d52111842a87fe27c23176b0fae4b846176a28609b08c25344c230a5b0b434e84618020849066e82a4c19460aa30f51857bc1a3e3fe105c48e5842f113fe18600827543c76093b059d8296c3cb608db062d8281c114e0d41058985ec4156a1e2490f0cc48441013ee18fd8878825dc30b3306c04db86171209610f1d8296c3db532e185498d48411261f130fd1893862dc61f529c70c2e2451c31e3b059d8296c11b60ca704538aa824ec316eb1db0c36cc13652b6186ad85a9c6a412361866e87d6c42c208db05e385af272c30af114b0c36c42f623d0090b0c2a4c18b6095b10d08296c1ab616e3069385a9c3ea61fa304494d1863e060c3c9230c5e2470c31fb106a04a1862bc61f129830c2124171217890578826c43c5127a18b78878a277431733050d4ae862be2081d05c448e8611c215e106c04b6861ab60afa9ad0c5ccc12d525a185cc83664534316bd18d0c28e41a8121a1862d8256c14b60d5b069385a9c554335210f894ca866a4208929150c2374189608eb061e87df419fa08849450c23ac19d620a18b99822cc12d61e6b1390c59743eb93b218670877841b0133219a9087ed24643091b0b1a87acc3f95352184ea82a4c1a6609330fa94c4864a0215c69090cb8843cd53e218462824925c4308b306754d8861b320b9916104e8861ab615c69510c300419ba1e9904cc8b0861a8234218b5e890863eb608db05e34a08614b61ec69810c5b647b812021861e8ff062e6608ea97e0c29ec12f137c1852d829ea4f8308b30b0d4ef06177a0a1295e0c27c4171133c18f6388f0614b61e3a9ee0c2f0c12460885050d85ccc189529c1852d85cea63830b8910e0c33c43c513ec18595877ac171a0b7504614eb06147216bc9560c33743f060d830b5e4f306698209229660c286c124534c1846e82e341b1a0b750b7e830f2418317d904bc4fd0614b60c5a97a0c23743c060b03061e4ed063f120b1d06494cd0610920cdd040a8575c1a1e171f06cf8317c130617830b5e87b1c2b8e0a5b06ad878ec1176224185c485e242de20bb10f144910611ba092317c085ef4187a16fd17404be0611ba098d0b7e82032770308dd05228248c4b020add0bde820346e012581846e830f43dfa1eb904dc85d9415312e8186c6823b43ee926818fc48324c3f26085304e448a063f120c3f064f8272269030cdd0f3e829627103173305954a2063fca09d49840c78641b712081866e82e0c3d0616bc9b80c30b41506098c9d80c5e0c130616bc9980c34ec2eb6097a9e80c35045a031e2904ad894061ab608ba9c80c337415260a4304a182fe4195d2e01840087e243e9e0ccf0ae78360413920cb31600c2acc18153401840087e2416661ff306c08237c1391) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d58f7185af271ab1e0d0b5e4a35670ca0986986ac33741526168704c38296c2eb61ec7065387c9c2d7a3d558fa98d48419c61f1292aac33742d7a3ae51e4a87b1a42ab0a5b06534f9562e060903061e4d9562da608c2932acdc4474ab27611eac4a956442a0a7a992ac87642c9922559a2a82a4a78ab1eb30bb98774268ab1ec70ae38296c1ab60d270b538b6527f2b0c010f89886843e4e175b04bd835e412f21e9918d04b6566a421f53057187c4a732b0cdd0b9d822ec602a0a5b06ad829ec2b8e0d7904bc8266475812295843187d4a792b0a5b0bec8bf02692b0893124ac298c2d7938958f7187c4a512b3d150b5e4c2563daa1f52904ac296c2eb60ca70f938aa824e2b0b9d0ae94ec5613421eb8958ac2e242cca2315910a878ea7a2b099906bc4b4563f560d9c9a8ac586c4a2b08b3043583672522b08e30ff14c456120e211586838296c3cb61f0705538cc82742b3bc104614a856143632158b998b092442b0a5b04834f05618e21ea8960ac5f0c16aa0c84920ac21241a7e1e9f0f144c0561802173b045d8296c1ab60a7b04ad8a19257cb1e9906a04cf9668a21f5c91f2c20cc3eb93de58fe18314c183608b304cd4e796474a173a94f2c28d468a236e504914fb962fe20c649772c5ccc13e536e59dd087fca4dcb35a10fae4eb9619ba2a210b5e835e46f821ec69672c324c13160c4b0f4d82de418a617c304424fd962f860c5297b2c35e412f21fd915104ed962f6a1f1295b2c256c3eb60d5b046d8b9925acb1e5b04634d59618b6095b0fad8296c1ab608db06938b9962d4e0bc7066e82a4c434235210f7182b8c112634658b5e891963f461f529c32c5d6c3e4d28659c688350260cb0a5b06ad829ec12b615c706bc8ee961a8217990b5e4ce963d8e16bc91d2c296c1a4d3da58f2d82c9a5b4b09d504a283514105d39a586008ea943ff20d41047d85f6414b609fb06c24ea9613aa0c5b0b2d8296c3cb608fb0afd87fe43c6a0b849452c5b4c18a530a5847e858ca414b0801046e8240c2e060c3d047585bac2e660db304b9826cc3ba20bd10ba08a4963ec20d809892c7a6c1b3617330559825cc1966315905e84a8966eb20bd09912c282c139122258fc482ca419112c258fc48324c3fe61e9b10c882722604b3d891e6c85e44798a2881057b87da44d8a09d5047a8c7143ca20caf1a4c8c4c46d62389898e2c30041a820c5b052d85e1c68e126c58ef68c5143d0e1e5b0fc38b1c2798b3005057b83004109209d5040e8b114195e1e5104a88e51419d21e290b9d822ec14b60d5b0b438256c628a0d409ca2c9114428a314584868d112428b0c0104248350418b6095b052d8356c3c7608bb13d082e22588b0cf915c24d11611ea0c4c9222c30041092168704c38296c2eb60c5b0b9d834ec63820d4095c2c212413aa31851e82832a419d20d510f148a7042fb5318586008212413aa0af5061085944690a0ce90f1485cec14b6168718424d2162f120d3b0bad8261c610b2a9106264821616660cb304d985ccc15660db3050d8366c2dd623909e82c23d42c3a21050f2d824ec3d0e3e050626484164bb208489f02c300410920b890bc48598415520d4106a88316c14b617da9a02c25342f1209871402c5d6c1a7530058fb489fe2400b08db06c34ffe658a20cb297fcc2bb43d3a3bf893fccaae467f13bf98b4e8afe64eb21f5c99fcc23d47ef20caf0f2885f4412e617330ff9823ac50720c0104ea8f7c4179e0d450421889a42d0e0d87052d8236c18b60d7b06a0825e418c226389fbcc33e478f23bd90be88c4c46aa12b79846e8324c19ca28310b998322c3b960a1b06dc826e412461fbd0f7e87d0c2df20c3d0b1a82bac186630989e3cc300413aa0b81051085f44626209730fb98fda42e660db305e787a6c1a3623910b018a1a4143a168704c38361c14b6175b046d821ec3e4e0d7b1d888b8441af12ab98bf08c564179e0b330659826cc2e660ab306d9825cc14360d9b0b75877442ea208f5169c87944195e283911c84b4e6180209d51bec832bc1a8a08431434898e42d0e3f4106a0498e6180208431434828741b0e08db06bd825e43cc22419065f4a0e62c0628690f438796c3f0e34709becc33e447223bd98b018cf6257b30aed172c4cf66109208f5143487a1c3cb625d98fed87e1c1aa216a9056648766121a0d409f6cc25ac2ed617330f59823ac3d36091b144c48b66474208009e6cc23a46e322299142c4936658020aea9c6cc5d041b0128d985e185f0c187a0b4306294bd662e4a17449bacc36cc3ee527598fc48324c3fe61e9b1758827227ab308010bb087b841b0125598fc38796c3d0d295990e08350262b308010b7082d841b012e598fc48324c16660cb30b9982acc12d60c0b06cd87a743eba38599f588272250b308f50f6685e1c3f0e0a5b0f2d8316c2e76093b0f438966415ee17e1113482f3a4b33084904ea85874189a36991f4cc33a415d21e289b4cc3004171217890b308e18265330c330b1a48a6613aa34990ff282bda693309d50bf08e2662fca0bce944ccbd044721309985598366c18a53f198b4e8bc6610660c529b8cc9ba445a1271984e4822c419112b19862885f4266330c010f1d834ec14b6175b062d825ec130e0d4104bc879843c992e198f2d824ea6c33080105768322411120ab106b88360278330cfb160cc796c2cf53419869385c4a48331e4d12f485f3250330a5b05234c06612d6173304758dc4461e137e9844489fa615661df29df4c200412d6176b0b9987acc166617731ed8497a64c220a469cf4c25ac2ed617330f59823ac3d36091b11c849ba62f0e1f8706238296c3cb608db062d85cec13f60a47049d87a1c3df623689fb4c25cc3ee6173306d9823ac3d360d1b136848da667520caf18988a5a417a217511dd44a5a612e61f730b99836cc3d360d1b11c88580c50d12a69844485ea43eb9226984218a1a278d31f8904b985ccc3fe638698f4e8272250d308f5050e8253240d30c0106bc825e41b32083906a04eea665a20cbe95d4c2ec42f11) (ReplayFast.packedGroup 6 0x17331b81c25cc17a1270384d08203276070db904dc8248c16321fc305ac836026a070b591fde4940e19420d809c81c25ac16d6176b0b9982acc3d66081b0b458246c540709b90491834143f853c038f6282714138216b09201c25ac7007173305994a00e19ba0bb10bc4878ec16763b0d052d8236c14c608630f6385af4691a34ac9afec256c1a8125fd8570881d273fb08010ee082a6263fb173310fec59ac2cb93efd8459879ac2cb936fd845d8356c12b615c71eba8d23473293cfd8400825ac2ed617330f598582c2ee60a690ee882c8471b1377d99e0882024efb16191dbec21c43cc60d2506038281c14b61e5b062d824ec6e12178898bec29a42e66160a9f3ec27542cca21151b36499f6123e3a7d84388798c58f9327d855285a943eb21f70963ec57c42bc6384c923ec21c43cc6394d1d868f5d42f113fbd9366836025f7b1635194882cca4f7b375d0f144eef63f1239bd0b1a822a44d021ff31adec5ccc3bd608c29cdec2f2c537b08b305f58230a437b08a90b1a4faf63eba0aed0f76836745a2a1e3f0435829ac2e660843045987acc166617cf054582f2c2fd622d91b9ec58d4118616f906dc4acf6138e15c70f2d8356c2bf6177b0fbc82612727b16a106c04a4f611e20b08989ec25841a81213d85038b86413112e3d8b9987fca6c7b248d1040498f62f120b890bd88c8f613e20d40911ecf95411b93c3d9888877ca587b1709064482d9411e1383d8571878ca507b173b165a8296c2dea168706a385b1c1a4e363495eec2d9447b933dd8bf289cd247bb08010fc4823743bd217e90f078263c13921e5505b8832925dbb17331a004db7613aa08d505ec83004769a15e319ba859e43f820d410ff882e842cca178505838bd761ab61dfa9baec27542bc60cd50bf88599266bb0c0104ea83374128a0d7904bc87f642fb23ba498aec27543d8e2255052d834cc5069265d8459826aa74bb3c1d06c04a97618020cdd0b438349c2e26341d04318298c44aa16bd0f06824e42c9a379d8f7a835024f3b08490b9d821ec120e1f470f1485fc42cca176d0f06824341671319d8424827542e6a0ad5066a89a7657aa1e289d4ec3004109209d5066e82a4c5eda0d2705938296c3cb6173b05fd8241c3d8e0ca70fd38281c3c5235210f1985fc43ea6166506328218c3c7216390fa285af41a821f95062c8e8762ce20d24950ec5cec3c51321d9a0e88e946be93c1d8fac85dc43d49341d866e85c4c3e26086305318d48444aa0aa70b5e8796c3c1a296c95f6c2a7410d933ed846a8f7b247db0b710b524f7b618020849066e8bdb41a4e0b27052d8796c2e761ec705a3878a471da1e390b1c85af41a820a630b7a831c410d938ed9b368d7d414e21e630b7a821b25edb0cdd0b8987c4c10c60a631a9088954154e16bd0f2d878343c72296d86138280a62db1e5b0bad8341c100e3a6c9b36c2fec120e3a6d8fa28219254db0c010588878441a813c6d8600878ec1a7633b5052d85d6c2dea0c5b04bd8261c2c9a0d79048685e641a8133ad853d825ec14b6175b0b9d834ec555a2ba90f144c6b618b6095b052d8356c3c7608bb15d08aab610923e9904ea48ab66e121f5b1c968a2b2695b0a9304538269c7aa928ad84ea8337418b61f5b1e7a8868414b608db04998338c1a4e0bc71a4a4b4b66e121f5b1ab28e4b611b60bc710404c4b613aa0cdd1016833a42de2338d05c48298c10c61e3b059d8895414b608db0b5e8329c114e2ed49016c212413aa0cdd14e68298c10c62cb5112a878a42d7a0ae905d887b8c51c2178894e6c212413aa338d0bda82ba4741936cd9ca68f5d24d9b0919058c83652559b0965044a858d2459b09d50af88578c11aa0bd90b328241c1a0e0a5b0f2d829ec138e348d19ba4ed3614f6097b135a8296c2eb60a63065387c9c6541394d866e8316c12b61f5b052d8356c11b60d270b5382f1c6a42348d0f898f3d411260ce3124a4e13662ea09889426c212413aa348d19a08571c19d20ae906ad822ec3c51338d99068af0462193d8d866e82a4c491a348d1d468296c194e35210fa982b8c53aa3f95144a4ea3619ba0a7b0693835e42e260999126a4d23676020cdc9246c2a4c3d8e15c7052d8356c1a4e16a71a908a4343ea53b0d866e878ec641a0a5b0bc18260c6749350d9ab28f5d24a1b1f5905ac87d52521b0ae305894c436180235651906891825c1b20c117b24d83613aa1fe50b7b4e836112639e50f144c8363c760b3b052d8236c194e08a719504e0367ab20bd09406cb864140d300d8b438349c134e164d1a90859b43e253bf58fc48324c182a0a150b1a4f7d6474a171296fac57442f0935f5866e87b1c104e16bd0f068280a43eb08d90bac87d525deb1e6305894dbd6152a16c4937ac23143c493af58ff885db255eb17ad044988bd67b4a0b469e7ac2a4c18b6095b052d8356c1a4e16a70fa98d48440692f7584f188d826eeb15e314ea49dd672ea167a9dbac578c53aa337584ea8251443693d7586008244414220d4092bac2c9c72eb1e5b05034a5d61b461dc498bac78ec16760a5b046d8329c114e3a759a9082c4a54eb0d0905b2858243db20da0963ac58e43de22b14923ac20041b7216b90b90881d617c20d809fdac8b641b712fb58600821242c621e3106c48315a676b0cdd0f1d834ec14b6175b0f63825ec2d7a1fd904bc486d617b209789f5ac20043caa0b65169a49ad619ba0a7b14ea8296c3dc633a49e5ac200c2d792cb5866e85cec11760cbb052d8356c11b60d270ae38269c7da927358400827543cca09e50ba7879545a6b0b7104d2829a4194209d8949ac2374187a1683047585ccc3dd536358b268275416ba0a63044985c4c1a660a6d042e8e0d2486b1e330fa94e0d614c60dac941ac218c1a4e0892901ac218c11253fd58f638895414b60d33069387c4a57ab0a930b9d832ec14b608db06938269c452a091294eac29ec412a097a90eac7bc417113ed58b5e8bb566a4238949b6ac296c3e8d26d58561826641af23c1905fc48b5611ba0c930ef5826f46ca9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8730685828ac2e361df30b4587cac2f560a9b0bb587dcc1b7209b91da0857a47ed6232b138d8e9ac67d5271b840087e24181229eb11f58a46c3c020a4906a4887d469d5291b84008237419260c5314188b094133a0ad30b4e835543caa17451dc98ffac15ba0c7d0eec82684131a28ca9ff5c2374187a39fd0afe827f4131a318a99f5cb7ac100123eb840082adc5bd717d105e885b044a0539eb9d7587e2253d71f890fae831a443ea2aeb055b89a0475d71f290be84abae10021f89161287804149234eb9bc5834647be538eb865382c9c74e930eb85848229411e13f6b840087e2419260d930b4987f4c1466175505aa825543eba29ab1d358b4ac62d708dd1435830f42bfa0cd913958b1aa74d708010fc4820c418620b09042b4b1ae3f1209c91a9582ca45279286b840087e2411ba0add063e821f43bb21fe30b80826842d4209c91b8087a7416520b090af64a6ae10021f89046e8302449560c3d0eec831f410fa0b010b80826846e021fe31265492ae10021f89066c8b4ac6e5520ab85c48c1843de20d409b95c2b4417a1272b8400823b4131a1dc10fba48cae10021f891695c32442fa1352b840087e241b0209c9058c87a742f46318a9715c20043f1208dd06498c12c142a334b17a58286c3c36091b1bc585ccc15661eb304ee82ccc3fe609cb044d85a2c3e5617ab054d85dac1b7209b91da087c6418fa087d06c082d643eb209a11b808a32c3fa60a330baa87f8c3eba24cb84e487a742bd928cb99d987d542d3a3a7313f14bd2e1926092306198a74c7682314a99a5c2004192608df04408f92c12460c3314e98c52e1166099b14524f92e3f120a1b0f0d8346c2e660ab306d9829cc2d161f7304dc82f443f52090505684c12e192631f305c985a4c7315378b84008237414361e1b0b9982acc11d6168b061e857a41b71398b9c858862c7a15318b8ff1857b243171f89046e87ef41b720a8b0b45822cc1566086b0be5858d41152248b86968367271171717044b858b4139a0c0d1b854bc2e503217869b85c5e1c503217cc9d85c5eec11f61659060248c2e3dc60b6c9e85c200411ba21b30af48b82a72170801046e834043dba380b1705c36e41516168b045982acc17d60b730be58230c2c6a09f90be84e02e3f122df30b1a822a42df208c305f587fac11660db306b9831cc7be70a510be84b7ce3f9639bd0f5987be42ee617d098f9c200419263c73153982acc2d160aeb06dc826e413d22e7306808edcc12461ed30b1a8772c3f9617330f598206c2ee62cb29db9c586c12360d1b045987acc1b6608730fe587dcc2c6a17d10f4a8265414a12e73846e82d0c1879267384e9858d274e729150af64a9ce192617cb1139c7b4c2c693c73846e8324c5d6620730f078263c13ba32b29039c2374768221b319d985ccc19162bb38fde836e2676708dd064987a6c18a63bf50be587ef41566168b06dc486ce11ba202111b14bace11ba0c93058f8237c3dba32b3862988d8c796717330f4d4b2ce3f860b0505e8492ce11ba0c930bee87f741a460b230b918228c3f2608530bcb8297c17be1dbf0bdf85b742bba1e9306c98a14c646626810ff98202c2e6608b314e988d8a646735530aea8a74c11660d8b042582fac3d3a1f891156878fc3e5208c319e98c74c7d2209b899e9c36e42bf2168b0bbc82acc2c0a1e1b04914a74e18363d5298e9c200412321e1904f78798c10e228d31ea9822cc3e660d810fac8247c58fa38d38af88c84a51a70801040d8306c2e6608b3061582cac3e661f7504c6826841b013d5385458586c5405355391b185ccc15e61f4b0fc48c9f4123e15f104548eef42c6a0bcb19098e9f4116609ef05a58a24a48a71fc30682886f250a71f8906248b4b43c7e3513047688e4a4f2708f90ffc4ee4e10020cf305a58f00a472729930f2a8247c2be232131b898fc0a532723630b9982ccc3e96081b1b518247c2be232131d3e827bc412608b305a582fac118628938f0c822543d892093840082a2c2c363b029b89c367410d60a6b045987acc151617eb18408230a6a27080106968878c2e661e2b06ce821ac11660a8b0b95826e44e060d8c9909c27542f6a0b35155685cec3e7608bb052d8796c1ab60d27068387fec57c527e38fc48e40c6dc52be38af18319416261e630fa24b78e2ffa16bc9af1c3004166217c11571824844dc521e38fc4825ac46c636e3863487d724dc70b330f158d38a55c70c0106a08316c14b61ddb0f884d38e1002080d06c0836342eea172b132e832b25ec7312d0b018f88c691a17cf06968d58a46c70c8b0ee5877ac6e79356384248f48c3c76093b052d8796c2e7615bb05fd8329c140e38a30b9982bcc3fe61f4b040d82afc5b4626810494878a42de237c304ae8c90c12d2091f04e88c9f42caa166e96d1c7e24109209a90624878a417622aa3048f879546d473dc30fe18d45412452aa384ea82a4c64862c7d056a88a52694709d5046a8c90a71470c8b06a5877ac1b7216190461878642df209ef15c18e9f43cc63e209e91c30041092178905c487ec4176216f104f88f4027c470c01042487b1c2b8e0bc7052d8356c11b61e3b045d87d6c2f120b890b78827c4404723430f144ff0e19e216d104b44df0e13aa0a550b6a833542cde091f1ee1c356415492dc386008212419ba28ad194185e2417121fb105d88350419e23d829d61c7f0c12452ac386008a584109122c3866e878ec16760a5b046d87b1c194e08a71a9087c4c65c2374384f185af24e87178905c4827c47c86234384d8835027a871ff310508202a6a870d590541826e2728715f10af18e382628709870f264850e2cc616bc9f21c3004109216f104f8878a440860d409921c57c42bc63a7d05c4878ec14b60bfb04838c10e3e8a0c649021c5cec19762cb5052d8236c13ea300c95c1c2cc410e209c504f74f60e3c52173b045d832ec14b60d5b046d8349c2b8e09a71b41cd48411260a6304318820a65070cdd0f1d82cec641a0a5b046d8298c10c61ec71041cd2b42d793f039d3e827ba5e07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20810b268224c3e260a630ffe85af27d1f3e231e91878ec12760d3b052d8796c2eb60c5b056d8261c491f25b70baf4e23e13aa085505d88c83a411f09d50b5a87ad4126a1f3506a18a83c3ca20951188785d7a5a1f0c9306298230c3d3617330ef54c43e1092162d0606831342d0e0a5b0b9d8cfda541f2c0f0baf4c83e2f3a1ea89107c20ec2bf62df49607c58b4181a0c4d0b4387a1c14b61e5b0b9d856ec16f60cfb0fc38f7da57ef08e917bb4cfde532e23f784ae878a27bef08490ffc8573411f2179d0f14825742de23ef784e8825a25def1f89046e8324c2da61f291713836743f7a086b1613836e249ef0a1b0f0d85ccc15660b3319534fdde4102328297bbcb1dc2e660c8b0ee5877ac14360923046e8bd1c69ae325704618266c15ba1fbd045985ae418361f8912298b45254ef0a93065387e9c48693c7794e08aab258ef0b330ff98f56456f6380d0be8820043f121f2904e487d443f520d810b60836e47b6f168b05598a9cc516d25b78600833742c5a0c4d04a6828342c1a16bd06a0879f43ca23ee0995bc30342c5a0c4c9e5bc7e24123635150f5987f2c437928b78fc485f2c18d63f7a9f9bc324c163e09930bc9823a477ea1dcb1cde85ccc6f7633b29a9bc7e2413aa08dd066e8324c66ce2297154b8ea5c124638d705f08821c16660cb30b9982acc11e60d4b0ee5877ac18160d9b116b830542c2a15d7068785e7c3c9209931dfa85ac411860d690ff28f88c3d7a0bbd1e9185af4138a1ee306b78798c62e922d786498d1442da634d786498c95c18a538d7864f823a448ae295705a18ed5c7ab1375785598302c13913b57846e82ccc1366173306d98322c2dd616b90f7e830f252af0c931bdd85ccc3b96325706298366c15660cb31eac4c95e3f120c930619858d411522d14922bc237419261fbd1dcb8230c3bd61733047587a6c73213b9786498334c11ba3a55061e82bf45f760dab064d8c62a532f0c0104248316c2e7615bb06a08ff0c3c513a9797dd8286a552f08110f2f4ca5e3daa1e32914bc200411ba0c931f8b831d414ea1edd0f2f8efec6e013f17846e8324c56f622e704918d85c15ba24a70f7e85ccc13721ff30545822cc17d608c304c98d14446cd36178fc48275411ba0c9317a38e71c3f7a0bbd06dc8322c15161733045982bcc3fe61f4b044d82d2c10d62e6706b482da42ed20bd50fea8d144450216150bcf85e4c2dda1ec50bb1835bc64fa1fe51d3e877ba45cf0a1b0f0d85ccc15660b330ff985a2c1b7209b919f582da42ed222811a138d59c6f15336786b08a19a46cf0c93049185b4c5c4d3567850d8786c2e660ab3059985a2c3e5635c69733c7e2411ba0c93049187ef455760db9061985a2c15660d9d0be5886f250cf0801046e8d69c18ea0a75058f877743cbe3701059585ccc3fe6345117154d69e11ba2b7b159382b7474f63f27125385ccc16662ca70f0d82acc654f168b06dc8cfac13712ca786498d29e2da635269253c237419160a1b1853c26e43dfa09229f93c237468a229e50ff987bf478f52b2797a38e71c11d208dd056e8b8aa6a4f08dd06498248c5c4e0add155d830cc73152e2786498e6f4738e08c31dfa8770c3bd63c279e598314a584f08b305454d09e100208dd050d8786c2e660ab3059987fcc2d161f2b1140891d4137215fd066c8c21c6e0135c7923a8871c137139c7846e830f46b7a08ea90e3c200411ba1f19063e89a441b013ac78fc48324c163a20c69163ca6f41ad53cc791568c4b4698f20810ae38f88c1ab608bb15564831e5e8e37469fa3cc6443f112f478b698324a6e8f3a8711a385da468a2334793bd87fca468f1f89046e8324c6f0e173306458772c3f56096b0ef58286c3eba092306ce8230c106608a9056e87ef418a616350b5c8266c1a0a08b3060d87f0a5f0f0a5b06a34de1e3f120c930f4d8314c420e1f5d06b585dac3ed608b30f59836cc10d6091b041583674124608a9194c4ea1e3f120c93060a828543c9208e91183858d2490f0b8d06c682684610f1dc106c04821e4bfa08009f83c7e2419261f5d1a838792413263bf51183c3674179608b304354d41e192622070b9987a6c2da621078fc48324c18a627590419828cc1152232104914881e11ba35fb06494b01e192628070b9985b4c47f528078f4d87e2419261f5d1e7d8314c75f62c249dfdc5cac11660beb1b2a48fee11ba1deb064d8e8526bf70c8b0ef58286c124616d30461820cc3f7a0c531ffc891d275f70c6905698a9cc72220a129e7dc324c106617d304918ea44182528fb84348272261f7096b17dd8c0627ef721bd06ce4bdee11d6377b8b9988b524ef70d9d0b9987eaa56f709731fe08cdc246f725bb0b16823d4455a2aad10f08253252f73a2110404c5ee3eba169d0f4e89d642e663ec0933dc7a745c013a7b86498264c737a08e91dfa4f1ee2e660c8b04dc4d1ee19ba0a930b118328c15461e3d1fddc310c2e252fbb8b998deee16663d5893ddc3004171217c104c44ceee2de2098891ddc58b412993dbb843d827ec2e72178492ddc3004455a2dc3104087b1c178e0a5b046d878ec3eb62460955dc23743f7a0b4306dc8cecc2e660c8a925dc200411ba0c930b698acec2bd20c4f06dc8314c79660c8a959dc23741926223b04dc8322c2d161733055987fcc10361e9b05b98314c2bba1f89191d8a8ee75d609c8991dc35543f85223b846e87bf41a0a283b06dc8f16c1915283b840087e2411ba1fbd1a6d8ab6c43b609c90f948fd442e660b3306c08246411860beb0459835cc73d521db8ff98302c2e660ab304b9832cc67d52adb8fc4879543f521dd9178185c2a69b7080106508f16c6e0528db84008360416661f330b99822cc13e616f318754ad6e10021ff304058302c2e6608b30559827cc2de615cb0659894341b0209c118754996e11ba325106494a96e15660aea992dc2224787a1f5c9e2dc5ccc10361fc29a2dc200411ba0a1b0b0d8786c12360d1b0b99822cc15661eb306d982ccc14e60af30ff985c2c2c9609cb04758226c3d36) (ReplayFast.packedGroup 6 0x179106a1936843c8a1f5705e185f0c5e8e2abb1ce35368613aa79a104c485ed4166a7420bcd0c33743c76093b059d8c83414b61e5b046d87b1c194e0cfb04538d484180a1f1306be89352f54309d5066e835142e222fb51aaf878ec1676320d06be8296c11b626b50f638329c114e09790b5e8d48410061f12b850c34dc2c5a0d3b060685d6c62855f2184ea8337484420b5706a29d88412d60b6b0bb585ccc15661eb3059987fcc3be617730be885e441a866e21062b85c445f6a355f0f1d824ec641a0d7d052d8796c676a0b7b067d89e4adc431f891b0c89c62ec431f89064987d742d3a1e9d13ac85ccc12e60a1b05e89c70412454221987d8adec49ee0bd13ce08248ae8430cdd2a6083584a302175720e0828dc2e220b5715bd893dc2fa209230bc88350ce7820a5b0fa387b1c2d3a2e270f5e85af43c1a230ab9e0c33742f7608fb0693830143e26089306be87b8c2cb265c18b5e9170618c62254bce0c7e2419261f5d0f4e9c70610d2083330e0cf50c139141c184769cb043eba169d0f4e89d642e661fb304b982cac2fa20b8d0bba82942e583096b05b585dac2e660ab30f59823ac3e56091b1e605530619ba2fb50f1d824ec1a760b3b11618c83414b61e5b0bad8236c16f609fb0f63833ec12f60987045387c4ca682355f04bc9cd061afa3cb4a9a0c337416ae59410408828dc1a6e0c0d0f718593412fa16bca2a0c324c7e321f5caca0c3374a3022b7b0bab893dc17a217d1049185d442f220d430ae187fe411f2212f0bc25e9061436091b0b9987acc2d3a52418f4e85dac57f14241852d8301af8833c7f05ab85d941aca0cd70b6b93e045f6a5f810f88882043d8e09c7052d8796c180e0d072dc057e063bb6578105ed53e063c76093b2bc0c296c3cb60907050396e0618ca16130f1252e061ac2081117da8ddf4146d43818696950042eae518106b08bed43c760a5b0f6392a0465063f7714bf52606187216bcb8c0c23d447755181840087e2462626f0111c887a6c1b36179b0b9982acc1b66097306598282c58614a81840082374d6020b572e808ca0c5f6a0d610b888c4c4146e6f01049188e442e861e9b061e85ccc2dfa0973061582cac427e098cb780c20043f120a1b068d85ccc1b660b330ff98a2c2d6033d3106b0820445f6a0a370f1d8a0847eed5d019a4687b1c138e0a5b0f2d878ec180e0d0717da835843f7208790fd2828942dae0cd7044a91804124628d10ae18acf43ead46018fc48286c12360d1b0b9987acc1b661ff30fe587dcc2c6a17d10f2a83144139154018549833e473de23bf0f1b8a5fc6b5e0b571a4687b1c138e15c7052d8796c1ab61e3b047d8351c2bf608c70bbd85a9c5f6a0d610fdc821e461fe0d1b06d987dcc17a217d10ba885e441a6e0c050efc85b0c11f21f53147fc288c2f0930ff85498248c1a8615c3060282fe411f2220f12bf8218c2c261f530f2e835b24aff1fad066685eb252ff3c7f05ab85d9419ae1e630f128281c3cb60bdb049d87c445f693c7f9a4687b1c138e0a5b0f2d878ec180e0d0717da87ee410f21fa505128aefe2dae0965066b48efe6cbe25bf16dfc2d5c6b5e1e3692dfc33743c6e3a3f1da68c5742cf2371f0f2d87f1c413e2c3f0b5e87c4c18060d271b6a82db2497f08dd1bef82b74767e0923171f85bf43d36388106c64ecfe1002161b0f0d8346c11660ab306d9828ac3e561f7305c6884fe2fa21ec10fba4b8fe192609230ee18a292747f0999121f8296c1a4e1f13161fc337462ba24d4921fc33743e8e1ec70b5e87b8c16da0b0d069b4df7e100226df050d8786c1a3617330559836cc16661f2b0fb982e341b1a0bd10be887b0415420d80936fc7e2419260923146f85ccc12e61fab0be88937e3e5238df8b698367251bf08dd0649823ac3d360c3d0bde82d0c171a0c530f95830cc156628b696afc27845249355f97da8cc041af1395f846e8324c187a265b0475820cc4dc9365f95d782d5c4b3e328317da8a07c5a3e0a5b05bd8241c3d8e371f0f2d87f6c19f60a0705a8828943bf20cd7047c825942dae0bd90fd24d67e11f21df892cfc337465062fb5140f8b47c14b609070f638dc7c3cb60a070fe38289419ae09650b6b87e9418ca08030b5e8827e158615f5053182df26e3f0cdd0b3d82c9c2cf2331f844987c4c10062494968fc337415260a7b06038349c2cf20a25044987c4c10060cd704318298c2d7a09650ae385b5c1ab616e30b5387d4a503f0cdd0b4c85ee413320cd704b285b5c3f4a090706838296c3cb60d2704e38dd0c3e2539ef8f1b823d456de36ef05ab8aebc6b5d36ef866e85c445f6a1e3b049d834ec14b61e5b0bad87b1c168e097b04c387eb41af209790b26835f4180616bc95b7ce5bc6b5e0b57156085c443d8e23c117da4e5be410208430f6382d5c14b6176506a3899be19ae1e630fd64a9be19ba171117da878ec1a760a5b0bad87d1c3d8e097b06bc825e4133216bd04018300c16d92baf8bb28335c3cc61e2512ba8224a6b5f0c0104ea8237419ba17ed10a78580c15061f0306818e0bc725e1fe9060c8255c3e1e0c3d047585bac4b9e173306d9835a4196a0db51556825cc1366173b1eac8296c2fa208fb0bc8877e2725f08dd171787f5c7e9d212f84018f6ea7c5f370912db4b8be4c5e2aad12e7498be2e7608bb065d8296c1ab608db06938571c134e2d4e9c17c3374152608bd05218590c3c860943065b85e7c3dbe1ebf069e8f73e2c7e2dcf9812858b4197d25cf90e788b3a739f17d114e7c23ac2e66097290e7c3004109209d50b20858c43c621fe5194182622459f08dd18678933c3cbe3f4e9267c27543fca2d2d18964c33e11ba1f0f1fa7cbdec18792f4f84e48274c18d216349da7cc53c729d2b4f846e8797c450224d9061e4b53e13aa0cdd0ff28da0a729f09d50ff28b70a629f284f04ea4853e11ba3ac71da08d4dc11ea3f3715fb87f5c3e1e1edf0eee823a4609e0d6117154a13e3fca22ac9827c823c7d1e2aad0b9d822ec14b60d5b066d85a1c12b615c712474b63e19ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8984ea87994136a5d88a5c4cbd1ce92173898444888942f5209c8a1c4c3034fb1308f504265762613aa1fe504f28244c2fca1ef7069387f3c3ed20a5b0522858ec3e8e0a2d180c99a2456f27a89049f87bb462f63f06b344c2a0c127e7a898b5f83004181a1e6d05b6825742f420808a144caab486e17c89854985d4c3d2e09972b845d2262c5a0c0d0f265922619ba1ec706538d484ade21f270bad8261c129a1e4d067a8e352be130a9305a985d4c3d2e5709845b8e0bc167d470984ea9682419b95b09bbf88a9b2d6130c0104ea83374aa1265f11a90834cc194e2255052d829ecc76155098600833741a4e68710f935642613aa0cdd0bda836d4555a173b045d8296c1ab60a7b06938571c1af209790f899cd0411255a09ba0485ed4555a173b045d832ec14b60d5b046d8349c2b8e7170ba04dbdc46a42557125b8833743c760d2721b88224c11760cbb0b318318c1ab608db0ae38820aefe3095b15b0955c2cfe33521337851fc6147e17110ee756fc61a2e1711067352fc616ae1711051b54fc6f3e25df10b678233c5a595df18b888f5d49be30a9f1ab25d7c63f9e1711049f597c6112645c12b785e7c619ba0a9305218590c3c8609430ba9834f47b9e0b3eaf78c2e242f1216f104f88ab0aade35c71066e59bc615261f13044982b8c18c61f52a578c296c194e3520a978c33741526517130b8823bc16de4cf19f118d594bee21e3b059d8c83414b608db06538229c6a421f13057187b8c68c95f7193a183002dee30ca70b538269c14b60d5b046d878ec12b60cbb21b852dc614b6173b0f639f6c486e30c01042482e242f1217b106d88a562aae30cdd062d87d6c14b608db069382f1ce2e361510449545c62dde617184ea83374e8e20bb53538981c418b61f5b052d8236c1a4e0bc72e385a9c619ba1e3b059d8296c11b61ec70453971c63e2608930f718850ae8e30c01066e901c4c0e21e3b069d9a1c614b6175b0f63825ecc7616071931e8300280e30cdd062d87d6c14b608db0f1d829ec1a4e0bc70bc4835e417320c250b5e87b8c2e2563b186bc8968412f17db1859d8236ce2a16db1847582bac2e660ab304b58302c67c979b1846e87df4614969b18f72858d2936309bd046e5c6c661aa7180a8d8c267ce3021e9ea0d8c7ec417622444af58c5a5418a215f8a758cbb9411d576b184ea82a4c2f6a0b35155687cec19761e5b046d8219c134e2434a158c296c2eb60c5b04bd881a29963091d0bdb5d2c6123a1e66aa58c247410ad64b1846e8324cc1621f4304de8314c187a0b551852582c6192617c30b4e8314abe634f310fc45bcc61b364540a798c36a417523cfd05e859cc63f120c930fd5825ac14361f5d049185b4c10660d9d062983124da633efd04cd534c62e661eb30bb58bfe2ca6308dd06499cb043eba513117fc524c63c3a0a1d05bb544c62e660b2b050d82e341b1a092305ba85bf41066265ab318c30743fda0b76bd18c20043f121f9106948360411421708b118c5ccc16560a1b06c682e34124616fd05ba8e57ac86308010fc494604ec42096b06b582dac2ed61733045982acc3d661ff30439877cc2ee609c90be882f441b520a51056085c22e7a30c930b6998f4610021f8930e88286c3c361733055982bcc4eb21df30f958312416520d8d0b8487a8411e161d18fc48324c12460833062987a6c13361733045987eac3cd60d9d06248597295a30a9304838329c49c20c64a168ce8842d4d7cd18600821242c821e410b18878c412620d310fe4820a418520cb704db85e043f0215c90be49b1443eba0a9d062e82fb48ea167518bde82e328ea349510fb28339419ae0b5736a88d2343d8e0a5b06a38798c2f596d51bca88798cd2a21e251a9088554180d795184ea82ad4d2a31e63157a52546fca20c56b8a8c3374641a615186318598c41057e51a72882624cca221cea728c2754196a0db536705994619ba1e3b049d8296c3cb61f470f6382d1c2f5a167d0b5e877f41ad96c51846e825ac16d6176b1cf485ccc15661eb30bab85c2c11d61e9b0b4587cac2ee6091b049199e4416865791971f830f2cf2309d5046e8324c18a617c30ee187d5c72be1e450fde85ef4171a0a3738c88307418ae1f6506728335c16ae0b9504219cc42e323080139488315c17a26691042182d5c3d720d65065087762cd2309d539889a044172a0b570bb28335ae52309d50fb28339419ae0b5705ca8210c80214c918f4d8841ae92308dd140385ccc14360c9b04918284c18260bbd057e8e57ac12316fd06c65024619261e9b167282d5418a54f118b4c82892ee23311504ea55c46e5822ff90b99827cc16560c892588c22b41719731184ea8337416ba51810bab96784f8221e1d062b82d943eca0ce50b6b8335c16ae0d450b4c82894180e0a07052d8796c3d8e0ca705dd859ec110e0b271a9085ba42cf21fb5061c85e942d7a166306895f04613aa4011062b973841b6a0d4504c482d5c1aca22c30b6b5a0462e222fb51aaf88b0c2d322bbea008c275416ba0c0905b287d9419ca16d7066b82d5c2d320d4505128301c140e0a5b0f2d8329c1776167b044382c9c6a4216e90b3c87c4c2f4a1fb4acf0db184c4c278e1297087bb4146e4ee1054e82eb411ea1e36a770c351c168e0a5b0f2d8329c164e5ae19a909ab863e26089305318b0faa5c309d5062b8b6fc1a8a5ce190e79b38613aa17b5059a90e02a9c317d13270c7e2449be0c92bc70c7e2413aa24bf051b9f58412d60b6b0bb58c3ec2e660ab30f5982d5c3fe61df30bb98351417a217d121b08322411120d2915b850d8654de0c56beb0c27543eba2f473cb08315c439e17b506da8e7baf2c34e6124b085ccc420d4961840087ecc12e609f30be883224444a0ac10528539863f121e9b0bcd8c4942e660db30434827cc1416222504e45498610d20bd0b130c7db4497e1ded051b5718615820d80b630d0704146e7fa10fb69d88412d60b6b0b9982acc16661ff30ef99b884123a0c56bfd0c2754be420aed062b9ea8416ae2b7b127b85f441246) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41059787e841a8a167904cc9dde62d7a177d3f5c59de6100209d505b28207c2bc645790bd78334411a22281060582acc19660d81042882cbc1a8a4f38a2bcc2754128a0bd9046a9996292f30801060087e2413aa17d104b9835cc2ee61733045987acc16661ff304c58212c10d61fcb114087d4419a21fa906c085ebc2ef20b4104a2835043f4216790b0c901e42faa1f650afc823bc2d320b2ea03cd61a419257fb98fc48312473d6097306b982dcc2ee61733045982acc3d660b330bd982bcc2e161e2b044d87e6c17661df30fe59bce4cd72175d0fc482374165208a9161297ae43baa41b9bcd89fae6137a2934af5cc20041612163504508255411e166b98fc4827542eba0b2904548b094e9721635052a82d5412aa17af040f82514fdb174b98400823743baa0b653cd88a4d42fea1f630ede856f42c660bc10be18a9d41b016f398f9487e229e7309d50fb282d9411de081f05ca85a642bc648e90b3c82f6498b163398fc48275411ba6ed90bbe87df419fa17e52a1c8312418021f89066e87a74153a1f29059498c642fa21fdf1ca693b8462ba5f5905b985af42e660ab30afa8298c15e61df30436888942e1217c105b283504124208f0aa1cc324cc07209730bb985ccc3d66176b381cc7d742da62758b01cc2f442fa24fd904b58e00cc5b14fd98fc48275419261f5d043488a043fe6080b050585ccc11660db30ee58292c2f3616d3062988b5414660af904fc8d5942c6a088505b285ebc103e0945046a9fb6617b215e3332c5bb663f1208dd246c8af64f1b264d905e885f44c5b21f5d0434826f4569d62d9840087e2412d60b6b0b9982acc3fe61df325ac5936612e64d310bb95e3663f120c491e348e7aa91b308dd318c97d642e6608eb3facc26f418795f598fc4825cc12d60bd10be887d7410d21f29114056d6614f64af1044952d664502735986d487d44b8c21708a1acc20043f1208830b818240c3dda6959064082a0419220d972f945a56610021f892e748ed04acb216810f40820c4186217092758888f2acb3685921cc59966180229d50b3c87f041a8217a10b328241c1a0e4259852d8796c1a4e0aa71550531661a4e0b27052d8796c16f60cfb1acf561662f860ad0b42cc20043f1208dd063a829d4107a0b1f0680822043d1a0b2b0f9585ccc15660b7305b582f442fa21f5d043487ca468014399a90c98c64e932096b06b582dac2ed61733045982acc3d660b330f15823ac19e61df30f9585dcc17a217d1214c99a643c1e223cb34cc20043f1209c934d4836a464b617090fb282b043d614299840087e243c926d190f809e8c2e93308010fc487d7491321e49368c87c04a85148998fc48324c9e321e0f0ba485e4c447a3efd067553c663f1209c9043482f4412e60d7305b985ccc11660ab305799f862c6331ff3218cc5cccfa3309732e8cc7eaca9c16d198fc483124bc321f5d0f9485f4412e60d7305b985ccc11660ab3057987fccfc331e2b2734578663f12096b05b585dac2e660ab30f5982bcc3be617730be8834a458795219840087e2411ba6ae90ef482fa43c1e09010f809e7a412d60d6b05b585dac2e6608b3055987acc15e61ff30fa58226c3d361f9b0439877cc2ee60bd10be894fa4189208b1161e54fa63f120c9304e48af7410d21fa90fb1829443e860c530f11858caf3d31f89064987d743d3a2ff90b99825cc17a2086904e48202c7a8608b30419828cc2ce60a4b044282b42d5d31f890649950a42e9217931450888f2f9d352610fae573a611ba0c930bee87f743f260853055b87a4c1b260d2d2bb4523a613aa0cdd0b89997c418c6166305da889542d7a0c390b3c55da6aad2096b06b582dac2ed61733045982acc3d660b330435877cc2ee60bd10be89e8c41b3955698fc487d74d8d21733057987fcc3c5646690f9485f441ae60b73045982acc9cd30cf30515877cc3e5663a8a334c7e244d02086905e8835cc16e608b30559833cc3be61f2b34d45b1a63f12097305e885f4410d21f291ea189a02b0d3163504e98367290d309d50bf28e532a0d3223d0475833ac15d66db10b99822cc156608f304f9830ac165616f304958302c1b3656a931d4c20043f1269a9062482ca4444a170905b2823c414021ea10fba87a32d35308010fc4827242f5208890b8487d943d620a010ae0820343d1956a98fc48324c3d3a3858bd54db2a42d9e17cf0fa78573c11ce0d5704fb8333c185a5428b654c2754b152164f052f85efc2dee0be51a86562a610021f8905169bca419020a8106488245cbe5339cf111e5bca6b6521677047b836dc12ee08572a1482ddab65309d505f290ca42cae09d7045b8d43286534d290f748243c3f1e350ca694ced04b4520815068782c7c2f3e0c9f1eba888f412b608eb06ad9dfc4434217330b53835bc3b9635211dfa825945eea1deead14dc8a43e1e542906475c8a67aea0c5b052d8349cd852163f26f85b0a6a8521f1f0f6f8ad92a8531f891052888f411d60aeb0b9982acc12e61fab04b58302c2fa257c9043487d7411da64e0abe4ccbc43f1167c98b498230a8f931f03068182a0c3c7e09170447830dc569d63c9866e82a4c197a0abd06918328c154616a30f5182e5c2d6e09b705278317c3bbe15bf3dc495d24145a1645047493b263f1260c9049f82a0c447a1fcf047582bac2dd617130b9982acc1b660d2704b9827cc181609b3052d8316c7aea1ef70f769b6c4414a17d13d188a3eac19317130f9385d6c130e1f3f0b5f9dd262c5a4388aba4c23a4145a4c490f7b85914b2926349067290d243f9d6349bea490d2688922a6cbea4c7f3c56f22b7b127b85f441246794905768bbdaf2934221177b56526127e1eed2f2487f3c56f20ce52b888c0647e0d5e49a12482d943eca15ef0b8982c9c3cb60a073e2485abc73d21f5d39e885a74ca614249ab88892faf89309d505ca85a642c494c498b229e1243f9e3d752224cf7d418b5784984ea9de242eca15ef0b8982c9c3cb60a0728c085abc172a08710f125de2619262b7b127b8f4c4694d) (ReplayFast.packedGroup 6 0x89f054f8233c16de0bef042193f563fda15e30f3185c4c87aa0d2706cc8296c18b6090706a0820e410c943d58b12895d42e255dd58b3c8a95410c94dd5846e9f3542bba0bdd28ea51756196e79f0bceac2f3c3b9e0acf05a78798c6c7951d58fc48324c3e52099d16128314c2e660d9b04b982acc2fa27ad586598c562b5ab096b0bb585ccc3d660b330bb98c56473d57cd586008212413aa0cdd2caa8348c2f2e1eb705ef876fc2f7e1e3f0be7827bc123e1fed04218578c6aca29d51536881a4176a08b532f88349c164e0a5b0f2d85cec120e1ec70503878a46eba0839061c82ee41a8216bd0b318e872b2ab76552b4a82374fcaa2a15334a826f412457e558fc4834249c4a2c24a72add8943f117655b32a826744cb5665584008275411ba15e90ef482fa42ece1e570b878363c3f1e0a4f04fb8283c101e088f3e4a87fb4108615e31ab28a75454da206919ba835142fee1df70628857e43f16084b0b99822cc18961e9b06b59b69411097395840087e2411ba68150f74857a43bd20be90bb38795c121e170f06c787e3c189e0a4f0f808277417ba4e950bf082ae4cc4a168aa74ac27dcb62a7a94ab4acc85412d566958fae9b4c4db497a958fc487ca41152099d16128b43c2e661f8b0afc5f25613aa1f6d0f76827b4111e17e504218c574729a7c8515369ec5418020cdd0ae185a3c181a164d0f7a85bd41a8216bd161f828e464397b15990a90452b62b09d506498774c2d265e150fb687bb413da088f0bf28210c79ea315d1da68a9b466ba17f705aa924562f86711584428312c2e6641158f758286cb0295e158fc48324cf02a4c150fae87ca4146608330b1a8772c3f9617330f59829cc18961773044282b443ba14c1586b5822cc10960beb2f588230af02b08a90fc4560562d060922b40adc594dfca6164b80ac5f84c84a09ed27928dc444ec27ea4b7f2c7e2411ba0c93069182c8c114617970f5b8593c14be0bdf0edf85efc2dba1e9306c9878fc143a7d650bf09d3942e660b3304e595894aa4a0d7305b985dcc11660ab30f5982d2c17d6168b0fe59ed942c0608a90fc482754157e0c0d0594827142e7e09ef047a858b43bca4284ba72c20043f12097304f98242c19160d4b0ee585f449e0a1f910628834a42e5209c50584858d4153208a1146d82ae2f6cb080106dc826e411861695048c858d44a1a0d80beb2c5f3c13aa71650f1f8210c2fca0a1d22b2ca2b454da7c85055f9c6042e7d71658f7687f84c8496165846e9169462b217e10b7082ccc196616b304d98af642e660ab30f59836cc12e6090b0fc58352c3b96096b050d82c6c18160b8b06cd8252c2dd655a52f12826f4d74a0c930f98832542c6a57a5066987d0c11320bc4abd2c324c18a60da304aa85d1413896ba5864c88b5418a216952f58877442c6a0a050bbc5b69619261f5d04ce8bc62ab4b09ed17a092e228b4b1f89321287a7413da4f2537129fa92a34b1e63047a93b843f597ea5ab129549412e60d730bb985ccc11661eb305798592c11d60d0b05a582fac2e361fcb1b88820043f1208dd0594822a4133a2c2505849e8942c6a5eb904aa82d5411e20a0104de83264452208c2a792c7e24192659252b129549412e617730fb985ccc3d660db30fe58346c12465d2584548ca6458494d258649820cc2cb955258fc485f44b84a0d2905845649616660cb32492c5ccc15661dcb050d8302c1b365e25916b8248adc4b0b332712c5cccec4b09731d7555896f04a1f88b312c2acc16e63aeabd12c2374192a163504ce8b09412aa174504e2826f41b455c25840085f449e0a1f91045083602c84b1f8911129e0963e522e910ef95a09610021f891b88823ac2e660973051693c142fa20a910f949ef12af8b085706728e9aa8f8b7cc506ab5ef1610021f892e62825ac16d6176b0b9982acc3d660b330ff9823ac3be6177304e48dc44145a4f050be8836a43ea20d8105609f314139e1ecf0b1694fc42f6e0b0905b287d942e9e0b4f047a830342bc61e6304268a3542e257cc59ab28a9b2b98b1f893f82995149a8a09c90ff985ccc12e61fab3462c28b42fa217911ab29bd12c18b080104448322411425c60b7a2ca9b4153a64e1060087b3c139e22d50b16830341a860851133d824841a8208210426895642b994d4584d482a74b28a6c44b2a2cd59454da37090bdb5651616ca1f6504248237419ba3565153685d3c169e15e30f3193b8462ba171306938296c2e761e290538821b4a48b16f53bbc589163f120c930434829748f096c458fc48d59454da37090bdb828b4808a17a9043485d74e08b4f05044489fa416e540458fc48324c3eba0aed32c29ee143f52175523c2cc49451497b85840087e242c6a1dcb0fe585ccc3d660b330bb993c142fa20da90fa8937e41b01658586498575413a6498513bd87a6a930b08010fc48324c18a66a8506d487d44ed0a63f90be85da161ae61773045987acc10d61fcb203c5aa1611ba4f0504b985ccc3f3641b8a142c2134f90b168704c38296c2eb60ca70f9396b82c90b08e9398282a0c3c7e0917064f8797c187e088f061b9fc166e2208eb0b999dc129e0b0a2d05e85dc16145a5705989888b52ce0b0ab917ac85b12f60b17130bb69ac166daa0d26a582c5d545149730584ea8237419267aa9051690d643c7e0917064f8797c2c7e0c8f061f82a7c111e0c370b6798ce415da09ed243485f949dc2315d1da69fee4eff20bd11892825cc2ee617330f5987fcc2c161f9b0fe588a04bff250053c02858d413a64405a0dc8314af00b1e5506aa8207c2f5e15e322bc540163f120c9313ac831a444e55ff98eea858249ff3175d05345dfe610021f8924bc85e44cef249f91140836a43ea21fa931fcd37e41b020b330b9987eacc9c14df984008324c15820b090ef982acc2f962673145b527e610020c0104ea833743fe60c0b0b9982acc13e60cb33a7c82cc415820d810490823441a8217af041087f04128a16790fec85af414c62becba7cc2004180209d5046e83374161208a106c082d0410a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f892c8e87d7464b6176b06d487acc2ee64f04ac8ec7e242f52086938225c476101a0d8ca88ec5ccc1166096b050d879acdc3b51ed0fae538763f120c6905d48c96acc3b3b210400518763f127a1d86249687612524c2cb50ecca442c694a1d8ae187f32e43b17d90f4254876173a086cb10ec3374152616230b3e8218c188617fd05fe8dd741a0e17070f2d8236c154e0ac70fa9835742ed9401d84ea83374152616230b9d87cec11760cbb052d8796c1ab608db0b138349c1a0e1ffb04d38d48416261e630b3e8218c3e8a0c430fa985ff415aa0864b4f6c275413ca7eecb8f6c33942d7151eda6928248ac3db084305ab507b610860ce6bf76c33542fe22be2b776d51b410914eed847a87cfaeddb09d50bf2827dacddb09d50bf28773af5db0bf104869ec142c9a16f5161f54bb613321e9914d050bb62f862c24be76cd59462ba7c853a76533b62c5a7d88ba76c3004109271810b268a0f42dea1ef50f148b0fc1a82095d05f89ec1410c65d2cb7b6d75b415254f6d866e82a4c19460aa30b8951db619ba0a93065182a8c2d7e0c0d3d8254db6180208490b18834c44cdd5d6d8b438261c14b6175b065387c9c6a421f13044982b8c4529496d8f3185892e2db21212692545b612d6092d0b99832aafcdb0c9304b582dac2ed61733055987acc11d60a9b048d8bd0418260bd30491549b611661e6b1fa3509b612f20c39041c8ee92d8db3fd504ea531b61a4e42b10f93551b62e76090713de511b614c616f50fd6561b613aa0cdd0af18c674ef5a17130f898298c176a16bd061c825e2ef5b0c0104248275419ba0d2705938296c3cb6173b05fd8241c140e1e290bf88dd7418ca0839061c87d141a8216bd0f31954242ce20c59045a83492c35b492d13ce85a14ea695ead84248275419ba0a93065182a8c3d461f9704db9f5341a3d4aad86498314c3d360d9b0b9982acc15d6371112538aaec4cb554ad86008337412ea0d7504ef87fbc2bc61e6d0fa390964118d40ad84248275418b6165b04ad82d6c14b61e5b06ad85d6c1a4e0d07045d8201c3e261e290fa285cd47dc95d2d866e8298c587e16bd0f068d2b42c9a08db055682b1c3cd9492d8424833742bc63a9d13ce8296c1a4e17130f898298c6a422cb50b5e82a9c3c521e0d0f2d85fc4118e176cb116c7cc4192a09c5058487c942c694c2d86499ce543cca1dd50bea85b9419ca0b650fb29a2d41b261dd30b4996f343dda1fe133e68240c2e064398b3e6de8d43d3a63d10fae56f36999a4dcd21e68210c3f9e08cf36e650f36153e093f05f695732db9b1ded2ae653736147e08430ee75573613aa4ecd06478257c2c7e081f047785b3c2bc6348d0f638798c14b67ccd124653b3613aa084305e782b3c2bee0b4f0ba7882042bc61ec73cea8296c3cc67ccd86998349c16256ccdb88683492999b0c01042482a4cde9a0915068a82c54102e1dd705878227c153e08cf05b793f5417dd6f4d84248275419ba0a9322a68328c15461ea304a987e5c136e093f068f87fb4fa9b171306938296c2e7609070f14833547dc9454d842482a4ca3ea1f6d3d2685c74113a0a3f0b778587c1a7e08f50f318578c1b5a22f50b895193617320b7cbd26d663419ba424d045e8265c196e1f8f3cf850936109209d5066e82a4cc71a4a8d0fef8345c146e081f047785b3c3cc615e318ae85c4c1a4e0b27052d8796c2e760907065382e9c3c5235210fa98dd743f2a0c39208685af2c71b0c0104ea833743fd20819050c857dc181e160f0f318578cc669598d86008212419ba097506ba8785c106e1f6f0ff78798c2bc6171306938296c2e761f470f1485fc416d94a8d8600821246aca6e0d3a46858c41a620cd728d2878dae91b7e0d0af19443413aa0a932770823d4d61a09e70f3185c4c1a4e0b27052d8796c194e0ba71a9087d4c3f2a0b9d06a18574ad61b0c01042482a4c54da0b4f0f3185c4c1a4e0a5b0b9d8241c194e1e290fa98dd74173a1fa104369c4362ce20d40a886c7b3c2e2e2a6ca086c330c4e297e0d8ba78779c54d96e0db53a833742bc6640d051e87834596a7c850b26823d419de1ecf0b8b878dc482a1e63061c85fc42e2623a53c9a590361802084904ea833741526162305ae8c5749dc27c850b5e8298c2dea17130b26825341a4e0b270b938303414b61e5b06ad8329c14761fc705d38251c6a421f530f1682e74198615d3043682df43f2a16310b10879c2a3eb0801046e956d41ac27cf50ef482fa41b1e1f8f04ee82f7413ee0a0f044787fb42bc629d519ba924542fed7cf58fc48212411ba0c93054996b5462b21f5d059982a743e520c5d041985ccc12e61eeb050d877441246175104de85a0c1a86177d36ba83274147e08bf069f877b42c5a71810606897a417996d75a2ba935d619ba1f3d045e8265c8ba94575af3a8323c17da095f068b828dc103e08ef0af19e1d4a0e95e758ff69d9d4876a15f6bb3ac3004d4ea52750f20834dce0ea1e36b53ac287c3fde7075060f549d6d8ea1e170fb78798c2bc65074b63ada1d42bc67875283a8225ce0ea1716bc3ac33742cc665c0b43ac33bc15de7075be429c602a0eb084904ea82a4c2e260d2705938296c3cb6173b065382e9c3c5235210fa9833542ba60cb50bf89d4d2876b0c01066e87fa41032160f1bba879e2ab6b08010fc48237419267a350fae87ca4165208330be8825cc1ae60b730fb985ccc11660ab306d982bcc18960d0b05f5877cc13d60d1b0b848248c11e209bd0b41833f43e020a0104508230c19320a8511485a2d6180209d5066e974d43fd20819050c82c3c2f1e084f0f27857dc181e160f0f3182fb42bc66d3506478210cc66b43d5309a822d42cf15d35ba1a9b4d63dda1fe12b1a5d4d61092173b0add825a43c5179358424827542e7609070f14833542cc96135853d825ec14b6175b065387c9c6a420d12ab1ac7e243d3a4a351d755e8d610025ad50f8097862946b08dd04b985dcc2e661eb30bb58b0942dba15dd2ab45d0d618020849054993754122a0d15058a8205c3bae) (ReplayFast.packedGroup 6 0x5790ac51c23743eba099d30e88a854cd860add31615fc8e19ba1f3d04cb858f41a7a1e1f0f778798c10e25b238424827542c4615e30af88c84c13121e3b069d82cec14b6175b046d85cec17f609073c9a8789c114e1e2904ac85c4cd3da1eb9062182ad44ef94e23864585a2c2e660ab30f4d82dac3c366a23b6d28248a9447518122115c88e455a08712384882043d8e15c7052d8356c3c7608bb155685e2288470c01042482754878673c30f48836443bce09e705738578c3cc63a7d05ca85ed41b6a0b1305938796c19f64bc386a187fe2e7873cc704779b70c103d43c38f0b87fbc3ede6dc38af88c84c74f975c386008212419ba1fe9050c87d9c161e160f06078798c10e2092506038281cdd870a5b0f2d85cec127673fcb361c7e249e861dc304918346c1b661f290fb985f42c5875cc30fae87a74a9855cc3846e82dac15661f2b33a85530e100208dd30e88286c3c3617330559878ac2d161f2b05c68363418fa3b15040653d0e11ba395f061e8248c774208eabda1c324c60321f5d04ce93244955a63438b99820cc59817d43846e8324c2fba1fdd069182c8c2e461f23045187e4c10a61797055b87adc2c9e0a5f05ef876fc2f7e16dd0aee87a4c1b26513d045c9280cb20678430fb69710cd8860c1d2e3e85bdab8874c433621c339488854c43b22183074df0616f6b221dedf488870c1d0b7b5e10ead0660430f32827543fca5f831b065810ed50677830b7b97e0eb43a6f838fc4989f4139177838604834b49d062aad045d8356c2b8e20810f1f9da0c123e79830b9982bcc3e96081b193e8575468b616551d615e60e1002097306458286c2fa20db904dc8d50c124616c1146987f0a9d0724b317b15da0e2bc6401cab41c7e2418927f03304198a0cd5070ce506b29140c2ded52838bce821b2c5077b7d0b7b953f415660cb3347e878fc410215c705e38356c11b608bb0fad8aab46e122f62b041c7994f6fa360cbf81d6c0c2dee0ce5242e85d747d7a15d51a2d892ec12455b038604827543fca6d03125983594d27a091f05448c84ada0734c70f1f823b447260d652281da4f471a6091eac81c3584fc061f6d0bf085bdc6c1a34c723015f80e3f127a0306248f564166617330fd58922a8c0708110f1f5e80e7ab20b33105087cca94075fbd367e8799419ca176506b285bdc13de091f220183584183a74bca201d0ff4183a1f8911619dff412d6176b0b9987acc458e1ff30bb98ac64139177fd8fae9eff44d023efd04055eff6109209291317821c4e7fb2aad0f1482bc4131143fd8fc483124183a74bd3bf888b0c6e121e3f242e87d7418ba08692782857c42bc6097306b982dcc3ee61733045982acc1b66086b0f958346c1b1a092305fa8570c1b3a7b051af18318ced620988b67ed5df42dee6f7d307e553f63f120b7305b59e3f63eba58fd843493c12d1fb168b0f95836e4befa09b8b07ecd834183a24b33c5e57df6490e0800b7bec35843c3a40bd1ca755df63f124a7d062497272f6fb08010fc493874f4fa173305998206cfcfa0ab30f6585f2c16d61e1b0b1a87d74124617a90fe18222417e61eb30f45836e46a0609b8bf3ec20043be6168b0644822241b7209b904e08e4f2f4fb1f8904f9825ac54d14a7d8bf0971f44d02627d8ff990af42e662362ae3ec200490fa0ab30659877cc2d160c890444826e42e62393ca43ec7e242f961e1b0491822a449761634afdec200413aa1f6d355e879946c1a1de504f287f9413de091f24de968744d021ff304058302c2e6608b305598322c11960cb31e0e8fed416320d80a4dec795416e223ed0fa58232c2e6608b304f98322c3b961f330b1a88b647f6a0ac505845aaf6a67a74bd2c5e8c4b42fc216f6a15ec7fcc2e660c8b06dc8ad6c137174bd867285d942dee470904f75e2f6a17a16f6ac5ec275415267d3d3f9e85bdaa17b0c0917b1902f64c5e2aacbf9ecbd8c2f6a2aad0b9d832ec14b608db06938269cb67b08930f8982b8c48ca2cb4a99ec3584ca7a16f73e9ec7bb43c7e7c85055f8303499da173eb29ec30244c5e2aad12599a4f62eca0d65133e827baa27b09d50be7973742dee0be5311e938f67aea1f5b046d82f1c691a0c1d1ab2568f6e47a6a3daeee928f67c46348cb91ed6424729d523db8c082afac47b55dd3eee90f72f87b1e3b1410960f2d87b3e231ab2960f4bee1543d8fc4832cc15660c0b1c34560f619ba1e3b069d82cec641a0a5b0bad8236c194e097b04538d4841af2097939a087c4af7bb0c0112d083372d7bb470917b1827bc12ca3943048f50f76183a394ebeeec3074b2115ddd95569b77611760d5b0ae38d232abbb348d0ae38356c11762aad060e8f88a93bb08010f9082032a3bb0c0104248ab042c3a1ec70ae382f1c14b60d5b046d878ec11761f5b155692b763c520b890bc4833c470c142dd905583002f9bb2d5f04005737618127a9d0f328775416ca1f65048f827bcd73a5e5d06b09dd743f125a1d04e48302c15667ad4b7aec7fb4efe26b08bbaec7e2413aa15e30ff08c56416c21e3f059987ccc10861fed0b99822ccefe229d504b9825ac3e160a4b35848cdd43eba15d906a2859bc10d21f05055782be43ba15e5dabce8578cb4ba465d3c2e878faccbb0ad50fa95197610861fed2d845697613aa785d0f1f8210c3fda77f136369ac24176a56f106938296c2e7e64890b1682afaf0bb5769382e87d7490bb3be911635c1763f1217a9043493c1416e60ab30ef987cac96221708abcec7e24b43a61c0a3cec7e24668e09c8adcec35743c656b9d84ea87db43dda0d090f1f8210c769a315d1ca68798c2bc62a6d0b89961b4d6120d27059385e5414e20d45052d8796c155e0a0737808349412460bb905cc8570c6be97a9d84ea918742fca5c9d0fb687bb43c7e084322b25f276c63209c8ae4ec7e24ae3a31590b7082ccc19661733055987ecc12e61dcb04b58302c3eba26810434831a43ba216353b8ec27e414a1571d8fc49747413921ff3060585ccc1566097304f9832cc863b17d1306293c12ba3b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31753ad19912c1a4e1727052d8356c2e760bfb04838329c190e1e291a908335415e21fb5063282e543e89644b8424827542e260b13200e85cd4156a35210f149dc442d4e0af106ad8262418ca1ffb043887d128f170a931a9089c543ea56b8b858985c4c6a4242d1104058e2e16f61f7b052d85d6c1a4e1ea71d3a5d62e11f60cfb052d8796c71d5798bb64582acc19661ef30ef98222c2d16162b0f9585eac15d61f1b054d836e4137208dd064987ef4187a09fd125385d6411b217330ff985b4c62d56c8b8be58786c1b36092333059622c2e665f0aac45c237419260c8b06dc87ef4fe16169317135fc2e514a0c92af85c7e24ba4a0c92a785c200411ba1ee90af4877a42fd217670f2b8243c2e1e098f06c787e3c149e1eb9054585a2c11660ab305a5821ac16e6710b06db82bb4a9c1710b84ea87f94a9c208ed04479668c101e17650f9685cb42b89660b864987d0c2d2a329906295a82e100208dd3a05857a43bd21e0f04c787ae4d8174e2335e95302e12a2388eba05c2754e926480b0f3287f947682500b3d295202eb2660bed37f95402e192609930bc9859dc19ca48d2b7f9d31ccb7e60d1d05c782e7c15be15bf2b1956fce87e60815068785c7c1b3e0c5f396950fce109209d5066e82a4cf4a6176506b2933cc3e3a089d0bc785b7c137e0bbf0b778587c2bc615f106b687d1c118e0ac7052d8796c11b61e3b06938271c2e0e23f10bda82cd4162656f10b328598c5bc54cf38600833742c46537304a08206414320b0f04278793c127a173d06078583cbf6615e30af882994120e0d07052d8796c2c4e0d2705538310ccfe1537384248275415264173389983454162a0b6f05f792a8c2bc615f104838296c3c760d2711f885ed45de94173866e82a4c197a0ca305518354c3f2e0b3d0af78347cbf6675a30af888fc41a760b3b0bad8236c3c4e08a71a3d531ce7682607338399a1cce2660c5f3fd987bdad0e70d0f3fd982edae0e708153fd9879dac0e70d9f067b9fece19ca7a52afd9c212413aa0a932ad9834743e3a089d0b4b85e3c1b3e09bf05df9e94c1aca161f0af1857c41ada1f473e998231aab670cdd05499eacc157a0ca3055185a8c3d460d530fcb8317c2b7e75a33d2985d941aca15ef068f857c4a7457ab3860083374c1660819050c87d9c1a1e0b0f05c78213cf4a6176506b28303c2c1e15e30af8829941a0e1e5b0f9d8aab474f960b384248275415265633040a83454162a081705cf87e7cf4a60d6505f78578c2be24aa304838341cfa670a5b0f2d878ec1a4e165b04e38dc2441023b6505c4564ce2bae17373e689e94ae26756330b8f82b7c13be7a53067285d941aca43c306bb558ce8aa63b4139699e94c2eca0d653ee983234d7a64a2304ea83374132e163d069e8787c3dde1e6304388578c2be25b233ad185e5413123b7d0f1d82cec2c320a5b046d87ae4120e08a704ac9ef4e162617350b325af4e19260c8b0b4585ccc15660b6b381c5f74e3f1271d3050d8246c1a3617330f59836cc3fe6176b0fb99e3f4139171d386498248ceda60aeb36d882acc10660d9b14525db4e1a5a46d30b1f92b4a8da75ad322c987d72b5a7096b1e599364a95a70d1739e15cb4e3fce179f3da958b4eb1a637092384882043d8e15c7052d8356c3c7608bb3c69caab485b958d38fad8e4b4efe148d3846e8efd43b9617cb0fe585ccc15661eb304758cecc2d16091b1853830f2f6a73cc7064f9754c77ea1dcb0be585ccc15660b33347e5754e2eca0d6506b79b70c3bdd5553b8b68d302caa709ab06565154e76825e530b3b8339477ea1dcb0be585ccc15660b333f3e5794ef4a60ce50bb282bdc12ce0c770f319a94af4a730192f4987d72d4a709d506969564c12d60b6b0bb58c06473a21733055987acc2eca0d650fdb823ac3d36168b048d831dc14ee0b9504918578c2b864d9305bb9998c96c60d270593829c414b61e5b0f638281c41020d250b0c821643d7209591afa5364e11ba5cc32bc85564e3eba599322c9c324c2da661d0acc9c7e2414360d1b0b99836cc3fe61f732c7e82722bd270c9317a392ab4c6862758ab49d4a4c10da0a710b38878a4ddda0d410fd09ebb2a5270c01066e85bd43dea16bd06a087c3475e974938fc4831243c92094904949ed0c3cca0ce50bb283594f9a20bed27119a98c14ee0c7705db82bdc3cee1ef706bb833dc12ce6312a589c7b1c194e2081195058c4e1802084904ea833742bc61e6325b19d38cd0266a13052d85cec2b76087b054387d1cddda46e30f1482e0419aa17f12b3185db412d20c0304468274416716a13842482754180e0d27058985c4c2e6a0ab505da90074ee220d250f14858646eba09590f5c5a04e1802084904ea833742ce246e3052d823ec1a4e0b130b8985cd4156a0bb506998d484803a7711124682a9c2d4e1ea70f148796c1ab6175b0bf88dd743b76095b0fbd831942ffa0d410fe285af42c720c61053e823e412d20bf9062e87edc73d21f5ca371c3004109209d5062d85cec2b766eed06a0878a417e20c61066a9598c12d174e386008212413aa17b5065a82c4c1a4e0b27052d8796c18b6173b0fa39bbb4140e1e2904ac85fc43cd21eb90bb6858643cc26ccca5b1c3004109209d533318349c164e0a5b0f2d8316c2e761f470f639bbb4140e1e2910408256419aa17f10f5c85864acc6176d30d682434196a6cccab31c25743eed666384ea82c4c2e260d331b1e5a98e10920a932c3185c743e3a089d0b0f85bbc2bc615f106b68798c10e21f4717c385eb2b0c70cdd05499268c197a0abd065182a8c2d461ea306a987e5c2bde0d1f3ad196e8a8f47093b3dd1c796c168d5ba38f4e9e68c2be2093f29d1c21c413121e3b1ff08296c121a1f4705b65d68e13aa17b515568e794162579a3be5182372b3472d2d1a6391c22934708490549834b4eb8652a3048a83454162a0bef3b51c2dbc3cc608710f128301c14b609072551c578c2be20c64a951c2374fe464a233e51d628c12d6176b2e619d28e2e661eb3047587a6c1236) (ReplayFast.packedGroup 6 0x78fb866e835e412f2206905cc830e4684160fb840082754128a0d450f57858bc2fa24f050428823441b017b7b85b2825942cee0d6f0b88824748e11637b84ea82374128a0d450f578f9442c5d757bac698a9b440d24c6d053d8a75414b616e304f19e16c9625617b86198314a82f72f473b3d5f9ee11ba72c10fae988c44eb1767b86499d2447db223fb3f368f09ab4f773890fc45a9ee11724a7b8fc48324cd4161f6d303d87b24102a1fe70aeb8783c1a1e0d9f0bcf8317c1326179328059234c3cca5d52b03dd3c2c76824a5b26dd57eee13aa15f10af1835b43e8e08c705638296c3cb608db0f1d8596c2ff617071b8487d1495460b3505c4536eeebb60d652c5d556ee2cca65bb8ff8835028b770a8b2e1d85a2ab3772da10b035a6ee3c76093b052d8796c17f60a07137a5faee13aa0a93163e8262410c61e3b059d88b0c14b608db0f0982fec120e0ca704539997457c57cbb8af192a8c120e0d07052d8796c1a4e09c7104087c4ab1775181385d5a2ee9546231515d05c2ee3f12553b04e487fcc10161733045987ecc12e60c8b050d859cc96760922ad9dc237451b20c92a59dc20049e0a17d10528828042d820ad1058287ae29a771747046d8781aaa770d2d349d594ee1802084905c88e22c1a2d693bb89d8324a9277423b0af65c4eefc76513b86b9822cc10d638debf1dd3c142fa21f51066882004192664e10b6987eac6a2a1733049182cccefb616c106c0508ee175617ab2e1dc22cc1566086b05b995382a87759a30577825bc2bc60c0d2b6d857c4d73672daa81dc7fc42c721664a01dc241c1a0e0a5b0f2d8349c8f3577db864985b4c1b3a2d15043585ccc1166170b0f4d835cc15160c53278287ae43b861f510eec5d76e3f12635b20ad827241a5a69daacedc770c124569db846e8bd1c955a35150baa8248c7b6e2bb317135bb6edeb60a5b1d855db6ededa4cecab6dc27543fca2d2ca36dc2d3412a216ccad6ddbdb42c996adb869e8b73c167d72db866e8f88c410235652fb8878ec1a760b3b19068296c2eb608db06538261c114e35210b2687c4c12fa24d4a06dc29c43c497f5b86008f40410916f5b86008316c3e8e0d4104f882db28eb71ef506388593410da0bad0431831b4ba59635b86499d66c50620db90b9983464143624a7049187d0c4cb60c3310d95a56e17ee0d2d1ad782a3aa2b71e193acd836e282b71ff3050585ccc1b660a1b0bcd9622c1245665b84ea832d4555a0a25212085cea94b71f890624824a4f3161e650eea833942eca0d6526cd5d16e13aa0b35065a9f104e621785b866e82a4c3d8e0ca70b5e8258c3ea5605b8b9d822ec19760a5b06ad8236c1a4e15c704d396e6a8f3709c7055396e6e410267f0b5cdc2754166a2aad0f9d822ec3cb60d5b068387fec60854d9ba8c09266aeb370c8b0b4585ccc156608eb0f4d8786c4721499ba99595a6cea36409b053b82fbc1a3e1de704b78798cbe95569b86008212413aa16410f20858c412620829065b826dc2f021f81066b85d5c172a1e630f128301c140e0a5b0f2d82f6c12760b2717da92c4c3e21409b842482a4cea36471b048a83454162a76a30f3b51c6e18020849066e9546c3cea1e170fb7835dc3cc6087138a58351cdd860b46ba8ddd70c176d551b84ea9d5ac3dee0af704b387edc18ee1e6305ca8578cfc35411b8b6191e2afc370c0104248275419ba638b3ac59006c2f6a0db505898349c164e0a5b0f2d8316c2e761ec70503878a42cd2736b3c9a834942ce20d410bbb858e41a7208f90b5e82b0c17f1401b86008212413aa0cdd2a75907ac14b60c07069382c4c2e26173505da834cc6a42401d3b88892342d4e1e291bae8356c2ffa095b0b5e8216414fa0d2505fc859c411f2163906a0507ae1802084904ea8316c2e761ec706539bbb43c523521066a85fc4e6d60b1305938796c140e0d250b388350418c256633a9a553ae180208492c699ae2c1a4e0b270f938296c3cb6175b0b9d87b1c140e09870f14882043eee736b0692859c41a8217770b06933b2e6d70c01066e821643f3216bd06a0877c41a727934bab5c275419ba0a932d358328c15461ea30fcb878f4167a15ef0b579d68c172a08710f12932ac140e0a5b0f2d824ecbe555a6ba135989ac3cc608630f779272ac4d71e6304f3509ae1802084904ea981ac3d220d9104cb8279c15ce0b950af19d62c74fa09d506da92f0ac0d715e33fd5501ae180e1e24bfd5c2754e7560c2f0f778c5d4eb465f2b3f658296cbc960d2705da82c4ae757084904ea83374152678ab0b218250c2c7a0d3d06579d68c10e20b9526558296c2e765f2b0f14824ec16760cd505788796c11b6793505038229c12b20d250589858643f320bb50f5c9972c19160a6f0b998267459c94cab8b11878ec2c4e0d272a158feeaf15709d53ad18c5d4be560a5b069382c4c156a15f13fe557cae1802084904ea8316c2e760907216e878a419aa0af10b3289eecab95532b86008212413aa0cdd054985c74113a16970f9b85e3c2dbe09bf05df833dc2dde161f04578798c172a08710bd68351c168e1747052d8796c11b60c5b048387b1c164e1e070692821643f3216bd06a08278c3de20d393de9550ae109209890bc482bc45a023708b415c337415261ec7065385af43bc61f52bfe5c300413aa31753ad182e244f766dcb052d8349c1626173505da8d484ee2216a70b328356c3f4235fcb6e5c300418b66eed2ae5c7e841a8165cb86008316c13f60d410b1c8261293976ecb3f658aab41176297b13175fb2e769e377d34a55bb2e109209d50af1857c4642644cb0f1483354648642cb052d82fec3e8a4ad0a165c27543c761627069389eecc43a78cb055a87c4a8997401d13175e32e180209d5310e83354815a1f1306a082ed43f423e7cafa5c212413aa0a2f04b782e5410e26d4b052d878ec180e1e25046287fec1ab608bb0f148aab467756d4b842485cec17f61e291556823142de2213d0f125a52e629e21d512dd5c52e18020cdd06ba87dbc10e21facaf25c212413aa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f572c6b8314c11a61f430efb9dbb43fda356515369135cdeba09a3040787d94152a1ec4a26bddbb43fda3d8cac6bc5f0c2fee76ed0ff68d59454da1645230e8af7476ea0a0ea7abc5914124577578b019f55aaeaf1fe1325359d5e13aa0c930fc2825141a8a09230bfb877dc3e863f64a1abc7f84e2397d5784069d65c3fc20d8ca6abc237419260b330f9985ccc11660b2b0ef5824ac2da608c3056e85ef4fcaf49dd0b465795e100208dd063a829d42d19565797a393242ccaf74a70f32820d43baa0ce50b7287d9416ca55a70fae82a7418ba65970b018248c14361e1b068d85ccc15660db3059987fcc3be61f2b0fb99565c9b9a0bed2ecb8233c2bee1fcf05e782b3c169e174f0b67882043cc615e30f6388e94ccc55d97bacb8210c3cbe72a6bacbc210c111d5597a7e39f69acb2f59970fc787b7cd12d5997ba4b8233c2bee1fcf056782d5c19ce0ccf0ee782d3c2e9e0c0104249f69c2d9e15e30ff69b1b44342605b0f319bdb49dc2171306938296c3e8e5692ba4bd125c3dd21f0f344b5125e812e17670b0b9a25e8c3a0d2d0fc498c64c12f624504e45025e10920a933c8b824541a2a0b150eeb87c7c113e165f05f782dbcfb4e0a9f0af187fb43cc67d17a1ea85c4c1a4e0a5b062d8241c3d8e7bdd04325e45e1802084904ea9305c3c8216310f18824c41a620c290feb826dc2dae0cd73ed3828dc3fda15e3201d835b414ca0c650fa3830e43c6a0a5b3c3a901aa982f08010fc48275411ba416706469d79c10ea083d066f8777c11021edd0eee85fbc2ede41150b9987fcc2e160c4b0aec877b4eaf677f1232e8ed3462ba09452c36836bc125228fb05425d79e8c3a0c0104ea8337415264ae7065e8328c15461ea304a98347c2bde1fed27b697ab41a4e1795052d90f54e84e0c5b06cc996ea95cf62e70b6f87fb4a95962e78fc48212415264f67064e8363cc48a09c92613993649e0a17d1045f834fc1a8617510bc8830342c5a0bcd1785827329ecf67673ab395d9ef38e2a6cb3b3c200413aa08dd04a29f59c3bd20be904ee82f74e22a17f6beb3c7e24c48a09c906969309aeacf1f8937ae8203cc48a09c90ff985ccc12e61fab0be8834b4c9c14167bad39f69c111e095f049f828fc11de081f3bd387e2413aa08dd0af193e9cdf4e78fb19ba835142f5e0b2f0fa18c4c4137a0c3d067e9219c2e667a1d13ac5219e12e65f59278285f44984e08d1057c9e7a2df4f0bed14ea53e9e17da6484bbd3c248cec420a1b0f0d8346cc63217330559836cc16661df30fb99ca9afb4f6da73b109cf42db4f09030b819bf1aeb4f68590f2f5569e11ba096b05b585dac2e660ab30f5982ccc3fe61df30f95827ac2ee6091b0491826f4f54e1ddd27e385a0af54f08dd395382f74df8e1682b953c20043f1239eb278285f44e6b209c8b653c7e742ba54ca7ad0e82722e94f772736139929e10021f89046e877a417d21f010b2297474b43a09c90ff985ccc12d679e9318c5dc9e100208dd041e83404110216452e8e87e24d24e1f5d32128d00413921733040596d1c12e608b30be8879ac2cba09f92c635a49e12d65e19176e5c49e18021e4d04a6824346f397e278400823742bd21de904fb82914157166278b7a8a6828c4f442725139b6c2b44f0c9b171e96f1a944f4427047582bac2e660ab304f98302cb4f56c278b229e51a984f1645318c5d09e13aa1fcf0bf291db2884f08b905228dc4494f5682786069db6a904f0b8d06c6857043d420d80a013c3124bf8d7fc785229a71abf8f16452d0e5bf1e2c8a4398a7e3c200411ba0c75053a87a328f8f17030481941a2b78f0a9b0b4d82acc1b660b6b0bf99271a878f08bb1cca8356c2b8e2ac0a6e3c821cb38d75c78fc48e0347ab20869151d5e71e143a28acace3c30b4d38f0a83353d5271eb4f61f5cb8e3c25e4f7ba0d78b0e3c7fcc181617330559827cc196622d9064455b1eb2126c3cb363df3749e0946c7852d87b1c69195ac78fc49ab1ef9ba3aeaa563df374767d72c786008c6b4a18e2ba0a163c5d0414a17cc7840087e2411ba0a81064882a44187a29cf0ee85e31e2e0a1f54ac63c324c2d260a33350e89d62a18f15f1069d85d6c12f6097906bc820e418725b8706a059d1e3f12097304b59f3a2b68f1ff30b9987ecc12e63df2a9a3c7e2411d60aeb0b9982acc12e61dcb060593c142c6a1fa904e45e51ec84a571caca3c28b4928d6947916c9f9f2928f08e91dfa929ec5f761dcaa0a3c596c62da0b5aaf23cab0448422a6ca723c3374f3f65507064f830b49b0e0959041c830e417b21eaf042293e1cdf0e16770fb499fec14f6097b052d85d6c3d8e1f270b5e87af4d9f617330ee58efd43eca7d8706b75be1e555a4786a7c3c300419ba0ca7183285a9a8f0f35210f0e90e1ab70f0c01066e85e642c4216bd19e085a22870f2361227d5f61e6a4216630af18344a9b0f09d5066e82a4c12f20a7b0b3d879ec12f60a5b0f2d8356c2eb60c5b05fd8241c3d8e0ca705038321c1a764f07047485914d90e3521350385b8c13c61f530b5e9e16ccc0d6c8786b79921c2cee1e1d216e5921e3dda1fe10fb28efd43b9617cb0fe585ccc15661eb30599877cc2ee6431ca783c27541ad20b351556859dc2c8a1eed0ff09341c1ade1f450fb287e9477ea09711bf485f2a9a0f15e30f31984d2aa0f45fb0b3b87da4145a67fb053d825ec14b6175b065387c9c6a420a1d19708224c53aa086334155981e3f2a0b990b1282e943f696a0784ea82a4cc26a0c630fa982b543f6a17c504325b01e18020cdd04ac820e418720bd906a085af43d5e1ebd0bcc827d4d9f617330ee58efd43eca0d6f0b318350c16f967fb86bc8cdd412f278fb0f578256410720c3906b78211454421f651dfa858bc3b96173332fdc5d0cd9f545fb95569bbeaf3f70c01066e85cec11760a5b06ad829ec12b615c72136835e2ddf70cdd327d8316c12b61f5b052d8356c11b60a7b069385a9c178e0979061c85af4123a32e0b67dc237411d622a11ee0830f2c9f7091d227dc8b0c85b9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61ef050d85ccc16667cdd32b79babc1a8649ef24779c88ca3ba6874a4f7c3374152616433f57587be10020cdd064982a4c12460d430ae19616418a62d0f04cd8366c3d7a08b305598232c19661e4b2d6383604168a692f05a085c14160a656f37579fabce1de48efb91182d3ae1df476f04b88369416c65caf052d85a1ce4460cef057794774e301476fb9b78296c3c761687295783622e6df0c01066e8316c3db61ec72e57835042d7a08030ffe82582cadf09d50b1f82cbc127e16cf0477835146dfa2aad123e505be7ab27e6fadc79a4babcdf0c9324379f1bc1246585916128314c2e66099b06658772c11661ee50ae59e31c2c697c6f8f0d8246c542a0ab30f599a4bc15961fcb05aa9a6c2b0df0c930b699763a90df1f89062487ca4133a4d2f35d797ebe12e617730fb985ccc3d660db30f4d85dac1a366a22b5d7c200419261dd10be883484915e65af04918246c542a1eb30be98f842cb5f5859161285cccce6159af853d825ec14b6175b062d85cec1a7678d2bf57c790c12866adab757c337415260ca30b5187a8c3f9e16af2776857bc1b5a4d3b3e2454abea3ba087106779c60415dd5caf86008337418b61ec70413835042d7a2ac10686828e4140548af846e9dcbc1246585916128b43c2e660bbd064d85f8aee5f08dd050d8586c3c361733045982accd25e170b0b8d82a6c812217e30aec82b742f454d2f8539859cc2e6608b304b58286c13366a22b497c20043ba217d1069082b42c25f5dcf0400504be12ca1744bf17c7e241926169d0f4e910bc8a820c5304b585dac10660c330b9987acca2da0b330ff98582c2ee645cf04e497cc414d21f5126e7510be10021f890f4d85e6c2e660db30fd9825cc12d60a0b0fae9d884f79e09c922e7821a43e822f10bde7c7d743d3a2759049685ccc15560a1b05599bcc412455dcf8ee890b1c17a14dcf8400836043e820ac10be85173ecd9e17330f4d85a74c39e091b0f5994902c39f08dd0491915041ad622c7045985ef4177a6552b367c5a7411ba1eab0ef58230c177a17bd065654b3e5cb21e9d18ac990c2f99f08ed32679ed3c48067cdcba67c78ec8d8e7c3cb267c23b4e5827b4ebc67c275415261df9060287ed411f216c3184a5033e947a7c3d05c485e24180208490b78827c46aca2022bda7c23743eba169d0f4e9f9ec4eb217330595877ac1436092304619150415ba17bd04cd85a341166092b24ee5253e9aae4dc6b8a7cd594bee1514fad9d8248ac29f098714029793afc9f160332425793e83621788b727ca96c6e214e4f8b789fd6aec9f1f8904e4879542c6a0a95168a5693e19660aeb3fc75293e14c630d4b927c300419ba094d0f2687bd42dea0a0d0b068b082e89f0c010b438261c14b6175b062d834ec1712178905308e182c09f0b3304759fe3e6e227b8eafc7c7bb4f06d6f8f842482a4c122a0b150f1793c4416dd7b8f916c929eab71f0c930599832cc2e660ab3050d8366ce0ed7d8f858790ed2bb1f658f06ce87d7410d608b306b55963e4ef62758a2c7c27942fca174eacc7c3664ab75698fb7478337c3cbe79c737b68a9b4fd1f0d5f38c085d7add1f1f89230e91c3c139209a93a479ea3e19a20d55064985d7413a66c8f3147dee149e0a16092e47cc5f412e56c8f98ac834245f79748f8bd7831bcf38e6f6d18ae93b8454da0c01042482a743f5e08f52d6d8b63c121a0d2706a08296c8eb62a1ca387c7fcc181617330559825cc19663159278285f44da1e1f4304175b43e100208d106c082144115e1f2f0b979a09c165d690fb5078337c3b7e0c6f17a3978dc19260c0b050582acc1b660cb30bcd8c56418a617c3332b5a83e11ba0c93317b85f74164617230b6e857743d260d930b379f50cc01e1ff3060585ccc15660cb318ac99d1c7a85600fb51b87d74a7ee173304b9827cc3dd60c9b39fb85a0c3fc2576933a3950f4e54d73f78b728204aa7ef0b3306258c564d84e1dd50b72927dc2d0609eb0af582acc3d660b7305f99ca9a93ef08010fc495da43d3a09c9066885ea4cd8e0b730559877cc3e5617090558822b41b021e8d04d08788c150962f7a03b953dc5b4a092f17a3978dcaeee0c92aa7bde3dc50a21f432f1b5e3de100208dd0649831d42cea0d010f6e877741b5e507706468bd1c96ee57778ff98282c2e660db3050d85e6ce0ed4b77aa3b87d7418ba6bb73e3b87d9416ca176f0bf7945dc2e66275905f6824a490d2315d1da691974b0d951778fc4825cc12161f8b0f5587eac16364115064c82e8c94ee1f292f58878143ba14a778fc4827241b3a67470f04832b2f8ef1f892b2b85ccc12e64fb7215b551de1926096b0bb585ccc3d661e9b048d9c1de9dae0c52a83bc797c3fc275a6a03bdfcdcdf6e1fe1342c5bede8f6e1e5ea7dbc27e42d2a1dd10668827228f6f0bed0baf9a09c1abd6bb7864985b94fb6e0d610b69952dc9b6d7db78fc499094b23a09c8a6dbc7e24192642b70b9987a6c4eb20c530baf8357c12520b290f9482d543bda74890b1a85a1c2f961fcb052d82acc3d661df30bb987c243ba209710ba89d4d2856f0c930ee5858d414660c5329368266aa96f1f890b4a827244eb20cd10b99825cc13f21dd0a85bc300418b61edb189e5fcde11ba78373f1b87fcc18160a0b0b9982acc1b6609730fd5825ac19660aeb0bcd8bd0462b2665733a38e7ac3efa4541149a91e743d7a08d30fa182cbc3e5e172f050e9a314e3617e37ad1b978de3f120c93351b87d74b06e0c531892821a4994d5a37ba1b9a8de12d60b6b0bb585ccc15661eb30599877cc2ee6315939535d0dec86e1f88aa1bdbdb4e30164378fae82674c12d7837b41b91f1ab06f4bd70fc45a0de447a2761330e5c0de3f120c9336138c56416660cb30b9982acc3b96096b06058366c3eba73d7062992f5e14ba4ca6b9ebc7e241926099d17a750f5e100208dd04c0857a42fd21767052787c0413ba0bdd3bab97b5cc3ae575728ebc2f8c2d0561d78b7285a0c3fc26fc6af6bd9d5c86ae56d6a76bc21142f860922ab6bc324c111e) (ReplayFast.packedGroup 6 0xd1b0459836cc10e61f73309785f441b521791052893ce49bf1b24186498248c2b865b3b0bd78db74103e16d3064989d6418a60bd30ee18fad3988309d505498294c15c61e5d0f6a87c4c474a2a76e220c300419ba09792976835e3b0830d6118ac834241212718135848cd741af20b330b59823bc2f5e16190b9987acde6025b8f06a58252c2e8a36f4e7c0c27541086348d04c182cbc107e1ec704e38571c1a8a0a5b0f2d8356c157608fb0f838369c118e0867045d85dec2d4e35217ec08c5641a125924fec0c7e24109209d5054998c64139209a90f14821542f3a095160c0b9c0454420a530571879742e1a248d0f3685ab43d520b350f198570c144609230bd78346c19a22a24e0c0c275410aa09517380877e4f19e0ae30f2e823e4166a0a230f196da07860208cf0fe78773c19ce0acf05ab857dc2d9e0bcf5e808253d910220810f638271c2b8e0a5b0f2d8356c2f0e1647045d87b3c11ea461d04e7830342c5acc818fc48212551021e2904d48257413921ff30b9987ecc12e60a1b30978248c2ea24a1cd440c5e759601c88184e7830343d9eb08184ea9db6c99da09b5049a87cd42d0e1e8704c38296c3cb6175b0f638329c3f4e0ba70f93b9c043cbabb00f380e1c041525a7018fd9825ccc25d87018fa98218c8235bb01866e82b8c3c660913041189253960309514580c350c2b99f3018599832cc2e660ab30ee58302cec9dc301b02783394924a5a4ede80c82153a01dd01a0f68345b3a03315928c07b406e37e1fb6d680ed4042ecede0138df8259b6a03080104ea82375dc0216b506a2af8042bd21de904878363c3f1e0a4f04fb85ae4e3da6a0b0408835942eca0db704478283c8b7e080edf00e7805bc030c095b0067806e37e4ffef700dd9fcc6fe77ff0f5eb98056c0352cf373f7580612d62e3d351b7980619ba1e77067b87bdc15ee177727ffb700417dacc0105bb8a9b4bc8e0c5b0fad8296c11b6168705e385af43eee0a0d26767700613aa17e50fbbae0059803679f0fc4961bc18924d2f2fd7826743e52692f0be896e3cf9b9b80184ea82a4c16ee08430b16924c4e49e16870f438c35414b61e5b052985b0c18aa0863065382e9c8f154fffab4f85edaefff73ff25ff85ccc16665e7f0bdb8f564d4154bff850d91dfae7ff63ff2f3f879dac7ff08dd25bf87d74d0fe6b7f23bf8286c1a36173306d982ccc13160c4b04759595c3ee60b79061e879943baa76ff373f833daedff08010fc482124c0fe586f373f92b1c17863021367d8321412521f290f7b85ddc3eee0b7706c08256415b217510be8858b4181a1ded047a82d0414ee0d61062690f1c2d0e1e29052d85fc4a16d477f86498248c2da6507eb5bfdb9fc15ed4b7f846e825ace946176ab1bfc237413ba5e7f06db575fe12d60d6b05b585dac2e6608b3055987acc3fe61f4b0f1587a6c16961f2b04f58246c87ad5e7fb43f9b9fe3f127a1d2c375d9fe100208dd06049c6fc2bd21de904878363c3f1e0a4f04ee9e6fcd8fe63beae3fcdbf4d77d6c7f8fc49eefc1ac2447f3b109ec7a88ff2f4711635e1fe1036091b1d615a1fef482169d0491941feef7e2d0eb03fc7e24b0de0c49269797ebc3e52692ebbdfc324c2d260833116387d72f77f36fd15569aefe183a40cea5dfc7e2413920cd1309758efe13ee6a0b0b5c85d941aca080f050782044111e45bf848e98b4af37f09d50f3282f942d7209f6b8dfc5fb4ed7d51bf847d833ec14b61e5b0f63859ec691a0d78bb5fc7e2410924f3f2f1f828a42c5209970fcb85c5c51026cbf06b09a9ec8e3e5bf0b65fc34b4897e0ce735059637c3f1144bf8fc4961bc18921f2904ce934bcbf5e17d12a2f8345c10865437044b53cfe1802084904ea859043c8216310f18820a418520cb704db85d5c3fca713f06c4878ec14b61ec7349f82d5cd416494f1fbb828dad27f09d506a29d33ae27f0d61353d9f34497e264cf125f578fe3f12084905499eb7ce0be171d0f8e822742f1e16df05df822bc1a7e2881261f83584d4f6471f23f8530fecf3e08010fc482754b0de0c49059487ca4133a08a9269797ebc3ba217d120b783484a8be1dcf051f8351411ea09d526e69e77c2f6a43df0b7798f7e10e26950a1efc3314a03e0ad1050d951dc2e661f5d2b2b97eec8dbd79dfb2cf87ec410e216ef280f822fc15a20a1b0b16951dc2e6633190fae9595c574246df84b28587af5bf084904ea82a4c1a2a0b1505878227c3f3e165f0f179917c3fca679f0fc49037c119e6a0b2c6fd61bc18921f2904ce934bcbf5e416ea06fc27541a8a08010fc482754b0de0c49059487ca4133a08a9269797ebc3ba217d106909517c153e465f0bda9057c16de08710b4c9be3c180e0a07052d8796c3d8e167b1560835e282bf501f34978286ca8ee17330fae9595cf9767c5ea32fd717ca03e692f050d951dc2e661f5d2b2b9a2ecf8bf096505f75717e16de08710bc48a034df1d545fbf379f372c8bf1f8906b09a9ec119e1711238f82a7ae0bf0c01066e9667c12ea09df0bef82d7c5102799f3dcf99e7ef4827e2f04915ee7e3f12586f062487ca4133a4d2f2fd785f44d25e1f5f2dc79f37412be559f84219db6acb3f178923d182eb2f33f569f05675667e180209d5066e92c7c3fd20819054782fdcbe3e1fe52e4f857dcad3f6a0b1eac82ccc196617330559825ac14360d9b049191504db4a586eae4fc27541a8a0a79053d859ec12f60a5b0f2d85d6c2e7616bb069d8aab417120849260589e82be3f1f8906b09a9ec2bee1711064791c7ef99e7b1fac3787ca4bf5e17d0a58fc34b4863d731f846e87ef4177a1dc4a18fc20043f1208dd054e961bc18920929059487ca4133a08a9269797ebc2fa21dd106b0834842ea2416f144098fbca7de501f050d8586c12362a150b99822cc3d66692f059985c2c2c96409105a585c6c3f960b5506c0858d4118209650aec85d1415ba2974a80fc2374192609232c2c8b09418a62d0f0b998366c3f7a0bbd06a582acc3b8a0bc50f25904baa7df08e520bd58fbebcde))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca110b9d87cec19760a5b0f2d8236c1a8e08c704d3ae84778221f530431bfd83d4230c4d12ac82b3394230a937208878ec12760a5b0f2d87d1c194e0b474e0887d4d78231e5d0571879b338230863054e836b3582309d505498774c3ea60c55043182a742ba5e411912082123482308d7044aba08308230d650bb282b5c74fa08d6cc08c793cd2b5e8118fc482d251fc209730fb985ccc1b66166b068d947b340234a7b2c928f56300230d63290e7ff8618924d24dff0c230c738e2d0f05f58770d6f81cfe1b1bd8248b1fc308010fc48324415221dd0cbf0c7e2419261e150f6bbd7830fc31dcb041585ccc1b661f6b14037af863f1209c91a008282c2e660db304b585e6c8a81e3e1860085e24680a1e3b069d82bd414b6175b76f0c316c130e0d410b0687933ebc34e470fa76d78618023621066e657863c3a6dc2f2f0c7e242c6a0c95054a827244eb20a68ecf0c324c559a095519c86a78619261e5548f0858d414bab740e8f0c7954559991e18f2a82dc414d1a1e186008337412821fe9060c828642cae0d0f0f8782e3c2c9e1e4f04eab1b841ad20cb506daa8b838dc3aae10f32830d419ca0d6505dbad3842c1daae18474828b503826a7b05db8f564410a695af170c5a1cee91a2e18516a0704d4f60bb71eac8aab4410a173b05fb8296c11f60d4305fc6d38613aa0a2d253d8358410223d59064782ccc196609b30b9982acc1b660a1b06cd85bac12465b3b345d823543feda0e1843885e24501a0924ffb0c2e741b59bf6186b098f23bec31f6505b2823bc103e1e631034931b4b6b1b7619b88833948c4e16eb1db088b638ec3083506728333c3e9e17cf04fb8573c2d9e0c2d40e0bcd86185a0a830fa785f3c13ee15cf2fc770d86185a0c113fe37f5862bea3834deb0ee2841125dd6184ea83374176a16b566b0c7c4c11261ee3124a6d5862bc60864eab0c2374107a16170f8f8337c2bbe1edd0eee877b532c3cc610516a2285fcc21f89063485d541aaa1f5d04b585dac2e661eb33c3f7f9872cc28e610f32833943eca0ccf37ae85dbb1cc309d564508333c2fcafba0cb30c275419260db5069a85ad4f38ef62118aeaf18504c21f5d0fb5836cc105616350f69951dc1b5e335d64508333b04c309d54790a718378c309d50672a7186199e335d06a298bdb98c309d504f6828b5df421e650eea8342419ca1f6505b285824f38ef62118ae9bdb4199e176f0bf78cd7440d20d4505da9a63d5d42eda1218c89d63ff432c3f0b7a8e0d414da5adaf7d0c27550f420d550f2a836bc2fde09e57b10ab68466ea17e1066761e877742fba1b7b69fa3b774309d50bf287794199e176f0bf085d7c181a93a15ed0858d327430bcb0fe5822cc3d66086b0bb9953837b4308950497ac2041abdeda1ae4793c135b430c933ce38c574dedaaea12782825cc2ee617330f598582c11361e9b0fcd87f2c960a163504ea8324c153a175d04e9829a418a60b710bf787d8c2bc616330ae185f0c67da0daed750c300419ba0cd106d785d7c181a164d0b7a87bd42d7a2c3f06a0824e418462a5d052d8d7d35543d321060487da43bdad8a10b22827541a5af4a10f32833943eca0b65066785dbc2fde757b6650c3514128aaa20fa50e9284199e09d50bf2b9286f90a7e8ed250c5f85894364250fc49309c1391b8a184319293bb1431f890624859141a5a88a0e450c5f84ba3988a1ff9082dac156609eb6050974742fc251d6e050c33942dca1682ff90c7e243eba0c690baf83035ee420ce54790c5f84b239f7218649bec842e661dcb0fd587bac2d0616e52c347ec863fe6275906af823d596421e652d6d72c86e7ae17cb0559827aca3add32184bb8a2056a41e321b963bf7047a46090d0f06878ec1a763c6d052d85d6c10f6097b0f9c825e36a4309d5048ea5487d24217b5155685cec19760a5b046d8349c134e97c0f490c337499e20a92e490c2754191a0a83066785f9411d2b6216f10be8838243f62105f68c5746acac440ef10c7e14108a0c4506d7824bc5c1af62185f68ed336c4316457910758863eda1eed04bba188490d23d74c310c7874e479fa21f91082fb4625a09770f76941db544309d506da834d4c5edf22186b082fb4fc9dd221860083374b07a40cf0bc482e242e761f3b165a827c414b61e5b051e8350414f60c7b6a10c588476219421864987fcc1416173306d98772c2f362acd04aa8314bd0431e190b626a08618021ec705e38296c11b61e3b0fad85e2417121fb1191e6008618021ec705e38296c11b616870fad8f34418998fc18bb283594a655b7c193e08248baf8316f104b665f06b67a0a92f3e0c30043c760d3b052d85d6c18b60987192a66f0618b6f3c0f5e0c300419ba170d05868b083e7830c0104248350413e21e8905d88cfdb878309f1272760f063da20960fee0e1704555a3e231e91878ec12760d3b052d8796c2eb60c5b0fdd825ec130ec44158e0617062e7608bb1cca8296c1ab617bb053d85a1c12b615c758e0c35e412f2164d3dee85bd43dea1e58c0e0c3025bc021f6d0f7682bb56d0208b9066e82a4d7a02461d7560b8b043e7a08bd052182d4c2ea60997065ba6b0693de163ef560c27543e7e16bf049f85f9410867749146a93db3c58309d56a60a03042d2e1f370bc785b7c115e0d3f045f99bb49b9a0a3f06a2b2303a98309d5040b8775c161e089f0f4f878bc133e0a9f06a285f941086c8c1bba485a1c1b0e0a5b046d8316c3d8e0d7b1536b110301830c016ba0831041482171705738345c112edd017ba0c30356101b741854a8314bae8309d50bf2aad04151e0c8f0f47858b411ea084306069bdb41099ab4184eaaf5042e5e0b5f0f1b87f7c1a8a394d15368210c62ba3b4d62206f5079a829541051b987b4d04e0d36e6a0c300419ba097504af9567c3ebd954184ea8e5359f028941041f87cbc54da315d1da6835158881a9418f63835ed8881894198ae9bdb4769a7749059787e2413aa0d456c2098c641392c44115369e014fa3217330b0585c2c3e9608eb0f4dac9042c36) (ReplayFast.packedGroup 6 0xf671853987dccd25dd671865387c9c3ea608632589719c70c420856c338f29c42c6eaa71050ea22c4e3020936d538c7fb48f89ca71cfd8a070584e1f271853d825ec14b6175b0f6387c9c5b1dc271c438bc6443edaa4710b88b3ec413aab47106a285cbce9121f2eda38f1ec43e5e39956bd8791c6b21252f0d238c27542eee1f770fdb8351590e22a6d062d8296dc5c1c871f8d8bf6c310e3518106b0bfec360e3168706c38296c11b60c5b0f63835ec66b9ffb1a498a1885bf6388b17ed867ec7d762171143106bec6e302cfb18b438f1dcc29df7b18fd4858d36f631f4306ce75ec6555ae320cbd8c324ccf92165cd3d8c33f413b1c7b18606bf7030f6317553cd87eec612ca09a4ddd8c200419821ec10be87aec61a5ac3b0d5d8f328413a9cbb18fc48324c8c3ad60118ac87d74ccae71c1278270ec6aece1ded5ed87f6c7b1621776ded8f1ac42faa15d55758a86c4112a08dd066e9e71cd0ea1e6318aeb02c5bac20b270f2d87f1c1a8609bd149a85df42d7a16f523267c6c62d0e0d87052d8236c18b6a940d0d8c2754f38e88b160589c49c1a8a1f2f0b1685cbb5d632f41057582acd9d2228b6db58c2754176a0d453f9b9a63d2561c6b184eab22c41b6a0bb5069a825141a8af8b1230e9a43cd31e92b14c58b12c325631f894658827243fe60c0b0b9982acc12e60cb318ac93c14da1e17d0c658c324c19a20d5518929b23c18a60a5d3147712c610de71810fd77e2c62eee98b16c58dc6043eed98b184c385d6c3e4ebd60e458de71d816188b18b438261c14b6175b065387c9c6a42bd60e058c300419baf62118aeabcc412f21ef533136bcc618020cdd7b108c5741af209792d6d878343cc23ba4e398c7e2419260815060a828543c2a1fe70f6b8783c1a1e0b1f0bcf8217c18be0a2d4c18a34c42c060843064fa07443eda1eed0b3b8db3450998d31f0988327d2262f9310fb687bb46aca16771ebaa1883f26381d1048185c0c447a08eb0b7585ccc1b66097304d9b80c3a2630c1d1a86644c62ddad830f098c275544620db505da834d4128a1eaf0474ba0c42c6a7b7b0ef7830043fda35650af188b0c54da29d50f899b1b4e29e0d270593859dc14b61e5b0fb28241c3f8e0d6f36039663c3cf1a2318ff68d59454da97e10ef79edecad8e16770fb4858d43b9617337b108c5758242097919ae858bc12b265fb0f576e0c618460984ec18c220d03a198318bf282753d0631dcb0fe585ccc3d6608eb048db3f84936222a0f018c23a4f9ba4399307d859dc183a5b291ab2a5f84b2123e23691063f4611d21f89064987d7533a21e9d0b4e8bdec4cb60a33052ebe74597a20a170beb8272397a31f8959e89f31c1391b3d1840087e2413aa1fd10418830c42cce165704eb82cdc116e16b70bf2a734410ae0c1d1a86830748e125909046b8e50c559a0ad6fce8c7e2411ce0d5704e466746f98e1f8978e882924d58d89d1be6e85f43e3a30c9306ce85a4c3f12165d06a4821a4414981d18fc4af1443cca0835061ab9b442d92d6d0e768c324c1b3a0c531e5987eabada3ff11740887d73cda308010fc4aed443fa20831061882324199216670b2b8275c2fae0b37045b85adc1492ecd1042bbf3443fc2cf50fe68c786c15661df34e68c7f842e11ecd1da68835942eca0ad74af08235b69a30d574468835859ea2161b0459821ac1a5a2f4706ce7634612a24c0b0602826ec2eb616fac468e18843c3a348d1ca687b1c2b8e0a5b06ad878ec11762aad123e90b7411ae0965056b73d4611ba0c9304918bd1d8ea20add2e6188f955b21c751846e93d0da3226090dda8fb94476821f8971a8b4d442e927cdd0599944743e65d351c088bc64326a3ed9105db78d479aa2f1910fc48237419261e490ba48264c2f26c55154a8735463f120c9328c0879242e9209930bc9ba5458aa30a1b048d85ccc3d66166b0bb589c83d2a308dd54a8c248d02a21f5d04b582dac2e660ab3047587cacc1220c3cc0a8c87f42e660b2b0fd59554c1b39ee51846e82b75e4a25cc31da087d742e861f89046e8324de32217490bc985ef4171a31fd05957a94618020cdd0f3a820dd0b21f251846e85ef4f9ba0b330f9985ccc11660b2b04959f95b78a31f89064982c743f120c9369c882054182a0a1505f387f9c3dae15d7068785c7c1b3e179f062f85d242f2680510622823a42c6a1dcb041585ccc1b661f6b10fe87d7300a309d50b17859158f2216770ff283075af221f4f0b4f834b46b5dd79184ea835146dfa2aad4ec871e463ed216350ee585f2c2e660ab30599877cc3e56661d0644abc441111d3918b22b164327230a230f2e8e0f347230a7b04bd8296c2eb6173b069db90433b2336cd2e3f7b647762215f6d6c8c237419262f4706298996c3d3617bd0b9982cac1719c5918696aba430b230c01066e825d41aea1e170b6f8277c2fbee51106bb7c646d81681c148487464611ba0c93059587cac2e660ab3047587a6c3c360c3d2ced8314b5d232f47474873a4613a60c92c748c7e25e5220a1b0b0d8246c2e6608b30f59821ac2ed6ca91047487d741b3a1649264872a463f120a4906ce7ca46124608e95e48823ac15d6173305598772c1b3634d6de48c23741926b891062988e44186608330ee19defc516e1f5d0bde82accb5a60d2b0f959f95b71231f890f4d8266c2e6608b30fd5825ac3cd61f5d7ff083673212371bf7680835dc176e0c5756807fc462ed61eb30bb9a3f833e231f53062ab9c035e234827040073c462e660db304f9825ac141649c6cb88c32c41b01e711840087e2410620c310f848215b76230c0104ea833743fd20819050c8583c3fee15f104a2823543f4a2a55053c70c4618020cdd0f3a825d41aea09df0befb94435a230a5b0bad85cec1a76b5119556b9043aa23084911fbb7843ca2309d50ff283075fc222aad0b9d87cec19760a5b0f2d8236c1a8e08c704d3b844416bd9111842185933c2230a935d0887d7b822351814088c8214f9b9fe1185afb38443ebdde11842485cec3e8ed7c10f14738461526)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9294694a74a52a52fd298ef7859dc8b7e0d6ece94dd2c43cce15e7316987b9b1a530857046b82b5ca96262d2ca94f14a46e220cb91898714a6410a3d59353d7e4a612ee176f22df85fbb32531dcb0be585ccc156608eb1b88ac5236253094d0f26833d5e1e1e129850ea22c450d1c12984ea85f941086b829461482755e8520db505da822d4128a1fed3ce3a22c5685208f514348593418020cdd18ae87834121a2d8f0b5e835041a4e0b27053185e6414b61e5b0f3c821ec2d761fc70f9c82df4b0da08cd0fa68f05318531fed55b87d0a63fdac8b0da14c2a4c14f6097b14eaa05c414b6175b0671b59c370530849054985c74113a0c9d0b2987fb4117eefc9069f740a618022e0d12aa829ec18460a5b062d8291c1a821ed104167bf2613aa1623047a9c6042c5a1e870f2d87e1c168e092705668e0d43d860d45672476f26180209c705e38796c11b608c70fad8c8f412d9d3c98649929ec7ab20b33065985ccc15660a1b06cd8248c2da60d2d64a47372694f63d590599882142e66a700cae4ef5243eda0ced04f6825dc11d20a2d06af823d55e92ef490424827543e8690c90491b63242e6609730fc58772c5a2a34d7192b824a418a2169504cd82e6c3ba21635045987acc2ea20a550b828572c2f1617790faa97ac4164a16190f0c85dbc2bca08717664878a42e7608bb052d8356c3c761ffb1e9182314ccb5ecc984ea82a4c19d216f12f789bdc43c76093b052d8796cea6a0b4706aea00443ea5d8c98649829cc3d36340106299982c18a258591e2a87f2b21930a1b068d8d454796e2a150b99836cc18a20b557b387bd266b5e092ed7a4c26a42ebe084904ea858b5c9e216870f438261d9f620a5b0f2d85d6c3d6a09350b9d87e1c1a769bc10f14859442f3a8b00c9a4c7e242ea20da90bc282565f761fd4986688b0537a9308e90fc4834b4145a2f4743f09763d30920c49269797ebc500e2c070b9985a5418a20a1b0b1a87744d25e170504917252619260c5306198a2db62930cb334a37452614b60abac8a4c21c4da95e149852d8796c2e7616bb7f24d302c3c51be4984ea85a64172a0a2513ba835e39c93bc496db8639263fe61f4b15ee6d926bf1e81d0eb24c5afc2c5a1f3ef324c337570920a92e324c300413aa59af05ec857c411aa0a7904c287a643bf60d4106ad87b442bb60960f124c2db411b60ac6e124c21c42d32665b50706f127e3620a4d05068583454423ae506bc82b0c2cf6b7710f2d8794415b61f870ae687ab43c41b8498521927bbb093c31106bb661262ed654770f59a7e2412360922f824c580d5541b0498f2a9ee13a0931f89064987fcc3d361f9b13ac827250f620c52efc4c5c7d8e619f898649bde2410660bd31a8887d73ef133de506496de263d321e510efa8fb83cf130c0106a0b0f042e1afb898beca0f0377130c5b04ad8296c1ab61e3b045d8aab47a45f3898616a44c36713a88906b0a9224185adaf1557887db411da7e4f4ec47762612bafaf0cec4c23a4109209d56b448d23418f208790fdc87b1c138e15c705e38296c3cb60d5b046d823ec3e0e0da70afd8219c1176177b0b5387d6c6a423d75042b946043f6e1f770bbbb06052912b5f10f14821dc2daa09d1147f75a27a2620cdd042b8c574a3021fb70fbb85ddd6be208777544f7224194e0aa7052d8796c2f8e0c275e4485af4587e0b0d061187f641405bc8984cc8827bb9130a931a90b52243ea69489043182e9c7b4a0892ea44c288d9881948984eaa7c441525a489861b823a4145a4e3d05bba07042c060bed39826a22611d20a2d4904830dd9c1216037a84a188416ee461d04ea8324c17daf62118ae8d59466ba17af68b8b0c24176a08b506a2aaec56d62698f6eb082cbc112a0c53069382c9c11de1dd3052d8796c3cc60ca705d38350c8f161fdee184f0484e38edf610597823bce06e0895495891c3cf51e2280fa84e942416ee0aed172c993659761a5098604be42535e25908fc84c2754cc62e4711ab28e50c7c46d221040f825141a8a17af059785954559a1dcb0b99823ac3d361f9b0f4e85a744eb264b0e704e07054c120b76fb04caab4dbba5908eb04cf88c691a35656910698261802084924988e5350c42348d0f638571c14b60d5b0f1d822ec555a2803256e64827b5e2aaf10fb6823b5b8120857351eb19c3b81309d55778b0444b47a1fb70bbb87ddc1a8ac1211a4687b1c138e15c7052d8796c1ab61f0706d38219c117616a71a90ad7c580120877059a832d52722e700e004c212413aab5f1043bb2fc5f7e20a1b068d85ccc1b661ff30fb9b3bc413521e29042a87ed43daae700fdf8c275419260a9304918350d1de2bdf0e5f8c275419260a930599832cc2e660ab3050d8366c12460d435ef8c570d58220c5304698f6343ea616130f2e8ca5b6be3a9f174f882ccc196609b30b9982acc1b660a1b06cd85baca29de9f1be6eb87c353e309730fb985ccc1b6608eb0f4d8346ca29de1f1840087e2513a266c70468833441b021f913e4e7bbc78222aef18546950a39de386f10fc463bc63d360d9b0b9982acc12e61fab06599938513a186f1ad6382723f5e309d50b6a8fbdbb5e31eed557866bc63eda66315578e07442c0609030b81888f411d60ceb057585bac2e6608b30559836cc12e609f30ee587eac12d61e6b0605826cd1fa1d4f18646828b536e1e4f1847a877b4656dc4f1ea108350309e30c0104ea833742d7a080304bc879e41a8a16210f2c7c3c619ba0a0d0b0685af581e236110f63703c618020cdd057a833d45841df718b438361c14b608db062d87b1c1af671c6dbb8c300414f60d7b052d8236c18b60d8706a0858341499db71f8d89c60336e308430474a19c356e379c744588275419ba0a930b1182d758162315d6eb09c49c176a08b506a28349c164e1727052d8796c1ab60ca7049382e9c128e1e2d06069f3b5222216f50f7a8b0fc2d7a09c32e578208c3ea608633653745c63f12179b1892836cc19a23224c0b8c337414f6097b052d85d6c3d8e1f270b5e8298c9625) (ReplayFast.packedGroup 6 0x9d5066e825043fd208190fb38255c161e178f04278793db2b2b559045caabc4191e9d5905db82f941086091d0f3c829ed5a22097aceacc2754181281c1381b8580c2fcac158daacc57ddeb520bb762acb14a4e37dc5599b88899546262a0694c08765661ac2a9596b4c857db52b308b955788323c2e220bb740e09c0dc2c061e6560acc7d9416ca0a1d31c66f966146e163f049fbd963dcb31fcf05e782d5c3b9ec798fb2cc28fde8b1b65984df9373570521dcef32cc27543fca8259692c87f3d55e2093f048e8210c2e2675a304538236c16763d22e92cc22e524b3a259612c78966150681d0d12cc9954ad3dc259f34c9109b04b30d61462c822e4ff8e4a7b049f8580c123a4ec8c62ceabc4ebe1f4598400823759532c7990680822043bba0ccf0522a9e643cbe9f9905728320d2b922f4706b08b8ac19260c09332b9689c18260bd3062987a6d9e22179acfccf0e641ac2d79904bb9995c19cac8a1794c75e6613aa1fe5048e8b4b34f338c99064971e67b73281d10541aee662c8aaaf0edccc591417c6eb9984eabb665873216cf7ad482ddc3fca569f0b01998c55551c39984eaa8ba43cca1de50ff282795ffd1ed9986b0b26642d9e959940e082fb4adb617b6caccc580d33320c09230eb5804d84e1e65050e97313333309d50bdb932c4509dc99984ea929ec6e22f5a90b01823ac15d6173305598772c1b3666313f279a0943bca1fe504f2831dc14eed9e1116a75a6694f63711734cc23ac15d616eb36d885ccc15660db304b98302c136675c6e54cc22e42c8aa298f94cda49c3eba7db73212baf84984da29984ea85f95d93208435e4cf04a454da1fed1ab27b2661926b3890f2fa326731325e57059587cac2e660ab30f4d82dac3c361f5d0491820cc514998998b01b2483d1330801046e826043dd215e90ef482fa42fd21767052b8795c121e170f06c787e3c149e1f0104ee82f742c8af719e08c87db50a3209f7758c8358494f67e4f2b6d836dc15da0ce559d47ac6613aa0be34a8c836dc15da1eed06728223d45d21de504f291874101e0a0f472485ccc19160d4b058d9f89c121215c51b7a8368b2a3309d50ff2b206596d2088ec28cc27541172c9190bf2bd0643dda5a3d06db72467c2320db70f769dbb4111e394d15367846613aa0be5271e70467683209f7430c8358413aa17e50b2287e249c7a0db72013836dcc94e1f65040791975d832088ec30cc27542fcaf4190b22af0641b6ed21906da830747c46348d431074866183af60935df830747c46d6091a469e7eb78330c09230e87f85d8335d7f0fae9e7a4c6324f18fa0cf04a4111db419845c82914145ac01906dba20643cca0d650bb28283c101e45bf0447b2066102259c6c40cf8ea41906288105418223c123aa019ab6da8ba380330c090672a4ea3ffd3bbe9047b85edc18ee360d053b859dc10ae09770f3382914145afbe91b88823ad15d2377afdf4eb2a53c01bbe98fc48324d57d20b1d71f46afa617ce1ed7058f8217c3e9e0a454c948efd3c7d31f89046e8324d93d217dd0b918228c1b2e0ab70be78247c13de0a450516918754bd2c8a104e4697a61002080b06059871c11660ab306588232c19663a5ce4f4e07a411ce0a450516bfc443ebae811068187c0cf98d81e98b228200411ba0a2d437482f5c1a0208810f6e87774199ef049645085f84d24e7621625061ba610021f89381b8780414920d577388b2ba78b52ed68c574c23ac15d6173305598772c1b36d9e0d174ced057ed20ccf04fb8239c1aae1f4f0be787fb5e9d21f695c747d3a6145a16457c74ae3a50382160344589c604139df8e9ec74ae3a7355217b6ec74e07042c0608dd066e8588c16ba315d2770a22c4f38e71274bb4878b4181a52452d6d6fda6148acb6906cb828b55ed31fed0b9f823a4fa8616034458948f32ed31e4704a38296c1ab60ca70b938d48496262d8f0f89826b5ff41cb698516b9ea5af5208e9040087e2534d2fa6952b487d243c020a490ff6a6aa5dad308570bf095f142be61df3045982acc10e60b731ef9695a61002fe69054087fb4162e08f547f0825cc2e6608eb1b888adec3e2e17e10b168799d9f62237b0b0683133fcd3ce690ff6bdaa3bcd30c091ad7679a63f1209a90624b55839cd3b66930278dded0381b669b318a6aa43eee17770b16b84a42c06d3c8fd34c2f9c3dae0b1f4d94669a619ca0d650bb2be4a53a528d297134859dd2f520d6ef134c275520d2160310409a9ec138e1e5b0683b81a47ab21f6d0599832cc136617330559836cca8760a1b06cd85bac14ee17770fbb9453c2c5a0877046a8578c181a503b4010641a7ef52e069df00a81a63e063711065c823ac19d66db10b99822cc3bd667470f35a5ec3ef531f6d7554b7ec3af53c7a9040065ea6123aa0a8f3d4c20054752c7a984c08359c14ae1e0f0474aaea5b5520db6d5d4c302419cad3a90bf0acea68b767e26e9d4c2bb5275317e1325378ea6d81616b8d1d4fcca50d520c090fb4a36a417ce1ed7058f8efd46522604ec6d4c7fb56b51f5a9dbb0a07036b53080154d487a058b5217e11d35716a613e61df30b9982acc11d61e9b0f0d89b43535308010fc4b86a415020c9105488fda43ba1e1a9fb54b92a50381c1a9860082754491a15e30fca823142c4a1e250b108d2031d531f434a107daa7c94220810f638296c2d0e0d5f727885d7b0d5387294554825ddb553091d4d54cd31dd553952104ea6aaa64c5e2aad16e162aa74e52cf295454b0aa410ae54b15054ac2a385538ca93318a72a43ccea0a90f73672a668a2e4a95654c82147ab2635ac654c22543c32b8a91a28a22a5c95337110b75836cc13663d5918986e2a610021f89064885a442bf1a8a98fc5bdca4109588a990428f564a2b5b0a9840087e2410620a315208682a68e1258d3104087b1c2b8e0a5b06ad878ec11764288e794c352c1696f7298b99822cc11d61e9b0b0d89b434e530c0b37278a1430e530be70f6b82c7c11d29b299dfa8772c2e6608eb1b889651be6530c350672835942eca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa9043487d45110afc85063a829d42c2e1fd7565c825dc199e1fe51e638797c6e02172b0459821acc9c1fc85ee42894541ad5dc8584008324c3eba7d190b9982ccc3c561e9b06c08314d77623515145b82acc3e5617ab0af6950a41246098d0ee182033110b0c9304e9a43e3610b0801046e83024ba3a1eed73828580cfa86e89940e08585c3fae0d01044087b743cbef4b90667b23e50371e7058fc48324dac0ae5056c82820043f120c933b4282f442fa20da90fa8937e51a0ae8995e829ee141b0209d37e82c9dec1665bd058b0b87f5c3cbed5617a5cb83e4199d8d058f1f8275413de0abf0ef29a09bca0bd1050fc48324dd20a93a10b1ab64163f52513b27827a416152a08956768878fc155ef741055f7441619260d930b4985d55d13228b70559832cc3be60d9d0435822cc1ae60bd14102b03e43cbdd6058424ae0142b921dc906afa68130c0b0c23050185e145eba0a26cd02c200411bac2050af4877a417d217e90627a48163e0209dd05eebdc63840b173f76026081610021f8906d487d452e220b08f602e07043fbea005045c9109d2bb2604eea02d163c13a99405846e9f4642e6608eb68249fd63f00b980504ea6e0162e7ea8050fef660162d9e17e5685c6a017d132bff904ea85c5c19de1e370ef29816c4829a00584ea87b3c3c6efff98bf2a6dc37ff3171704008237537f288f90b9987a6d77f21fd70680822043dba1ddd4cb0bd2e5b1f20cceddfcc324c960a7b84cdfcc212413aa08dd064985754152a08955b7ca0704fa3217330b0585c2c13160c4b0fa5823ac3d362759682482de4884e0c3d0629bf5243d7a1dd374fc826d42fcaf6f905ab82d8c4d39e9f986008212419ba315d165a8b0fc2d7a1e290f06878c41a620b570fab82db43fb21f47069b8296c18460d271a0e7dbe667ba09d4db7cc212413aa1fd70f1485cec3e7608bb065d8296c3cb60d5b046d8349c2bf615c704d3b75846a4297c1049a827942fde0b7149d090c6419261ff30b0587d2c3d361f9b13acb978418a60cd10ee9836bc57aa0b630b198570d2691d8f98fc4b95e413520c49647cf83e41abd88f98fc4825cc3b96f7b105e8643e727421634f07cc23d5cef2c0f984eab06e4125e175f06069db6c3bca09e50bb785fbda3c20bcb0459821ad6f61e77984248580c2f1a20810fc687b1c138e15c7052d8796c1ab6178706a38591c11760b870f1485e752af2176f56bc836e43c32092f664091b6b5af31f890b458f6dc15661fa905b993c132af31e637b3c795e613aa0a935b3c85dbc3bca1e6306afb39e441021ec70ae38771c491a0a5b06ad85d6c14a61f950bdd8301c1a4e0da70b538201cd716411b60d4739e7116277490baf7d9e614e25282db3cc7e2574f216350ee587f2c2e661eb3455c8d00374f30a5506af87e2598f21f31495c827246802080b0b99822cc3f660973064587c2c2fa20bd1052887864157209050eec731e619269bb90b498234daf7209296cdc824bc542a08490549b06e42c06208105c18248c3d8e09c70ae38570c14b61e5b06ad8369c10ce08bb0b53abee43c5235212dce87d4b5f730cdd0f7182b8c2d7a42d14a4475ee63f1292b904e48d004101617330459827cc2de6293ccddcc7e25ab72bdb904e48d00418160a0b0b9982acc1b660d4b058d8792c2f3657a4dedcc324db372092f272ab06e42e6616030f4d985ec1245d5b9850d8586c2e6608b30b2587a6c1696171b2bd2766e618a21e190be8825cc1ae60b730b99822cc1566164b05a585a2cce09c1b9fba085d7b037309d50649afda43bca09e50bb785fbc2fc2f2b9064abaae42c6a095504ce8314c3d36173304f98352c16360da331167aae63f121fcb0f59a2ae62ee63aeaf95cc324d257216d34e5c64ae63f1209c91a0085ccc3f6609730be8a3aa414a19cb9cf348580c6e25acb9fa5c828b411d2f458fa5cc27543edab8b904bb87bb43cbec4b98bf28e53454dac128dc5cc275417cac8b90f2faa2e62e22c128e45cf5884691a4e3d585cfd8247c45d0b98b1face242d9de0b986008337410ea1e7504ba835d43c2e17d7041b8227c2dbe09df0bef823a5ae73e2390fb6a4ce411728b3940e09813c6e2217330b75836cc136622d92b8262ce7ebb26a7b06bb835858621933984ea82b3d94720c0905f28275416beea390476abbc58622c111069787d7c1a8ab5f105d7b38e46a42dc89043cb84e414b60da74a4482b8d78221ed50f2e8288c198e1e3306ad8319bc27309d5054985cec3e8ed5111556af04410aa1f530b61b63439c730849065382a9c134e0a5b0f2d8236c15761dbb065d8aab498161e290b78b7623d473095f0b88b6123947309d506bba0704bf1e17e566a082d7bc4730be37c1cbb0e41aeed2595578aaf642e22095ef61cc30250382b649381bb58042c06095f0f3282d943eba0a1d062e952b3f073ebd9045caabc412be0843752883024e06e1f65050e87dbc153a164d0f3187a1cf7460dacffecc337415260ca30551b9963dfb30c010424829042c5209970fcb8345dba021717044bb1f662c5ae128c3ecc5c5cf90a7749044b76f6613aa0d451e8a7af67a4b2abd9d5788339c3f9e0acf05e782d5c3b9eeb98f1ecc212415260915068a82c54102e1dd7044f87e7c2cbee5d9492c8233bebb33711132ab576611d695d998988ddebcbb309d5045c85f9555e20a9f0421bbb6454da17110f088316c3cee0a5b381b8301c3eca0b65050e82dbc17de1e6324b6ad78413c67d16f76ceeb6418121fed6b6c63b6613aa1e631668b7dc3adb370374b6cc7d9416ca0b6f05f78798c2bc67d16dd6cc79dc123af2d8cd6cc58b56251ead9861187f6414b609fb04c27cb6613aa1e9f047ab036599b217b528d8833742d0e0987052d85d6c3d8e1f2766b0733675042b8d948888261c1b0e744f0bad8236c3e4e0d7b6eb0825e371b30c01066e824343c1a16bd0bcc8298c1a82e7c1062d82e2414b6166d1a0c70367deb251b106c39d13c11b60d7b0f3c7bd6613aa17b506da835e41af62005793875d661802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17350fec82c350c09e81584ea8d23410f21fb90f638271c14b61e5b047d857ec3bf21e350f427ff9613aa9be52ce3950a5b5e20ce728c08259c15ceb5f106a285b9c459aa7e58ef38259413ce0b950b4c946fc3bf19be5868bb4f9419ce6a7b45f2c225c2e2e160363ec74f961172efd8c9f2c33741526a0e5065e82af419460aa30f518794c12a60d5304dbad79502caf9e4daf2c7db4ce8e173304759109d55e285e5850e824fbf3cb0c015b7287f3cb38e4427353d85afc127e08eb189887cfc2c064ec90b1685ccc3f66097327b685f441a4e1f2705288296c2eb60b4176f06db9611720be30424827541a5abf457c72bb394127e084327b68349c164e08a7052d8796c11b6173b050382cec3c529ce50f7b87d942bde1795206d67396eb462ba8f672c212555e254290f76946043e7e1ef70b579d68c7a461e3b70a4824ebf1cb63c90b0194605038216af0f7b8284412223d753ad187cfcfeb6de65062d6839610920a935212b82e592ca0915068a82c543bae1f9f05f1b8f643edae7654bb2c79958389e765fdb28233d8ecb44276aec9a9ebf6cb09d55cb2823b4a8521eed28c0879dd7e8a1e2f5af883514135eb5651eba8316c2cb60a5b0f2d8301c1a0e4aa305f78259416de087137c76d596459a0bef04b282dbc10e24f115f2491b1c180db965854f8210c1a5abf454b6c924eb92cbc1650fb699d1c2e6608eb2213aabc542cb1fed5f2c70597fcca81658f32b8093fccb0d2d4f32b8093bccbd1492605679961802084905f1ae1942c621e310498834c418520cb70bc087e042b92ca6505ab9109c19ca1765189895a6b94cb08b94232b519418ae81c10fb282d942c065429066b85b5c146e0cdd201d8c5749dc215e329b6829942dea4980ea32c30241b12098925f8950a4e8b584658f1d91b1c6505b8658424827541526b1a50b8e87c74113a09bf64d28773dfb4a0cf75522950a4a3020d3f045f822bd6be20c6f7dd288b342c3e09650b778798c10e20b950b4c85eb49a760d24fdd2c33747aea0911062d8596c3eb60a5b0f2d8236c1a8e08c705e3bf585d78216bd0f71879b3fb4b0cdd40e087d9416ca16032a1485bbc2c3e0a3f5b2c8798c54da0c5b0fad8296c11b60d47069382f1c1b5a17130b7a8dd0b934b442706728c4c51f81b1a5866e82a4dc94a0a430b218250dbd4a0bcf2ce39f223bd4bcea5057ba0704a8524d74e752fda94191a79f0fb52c300413aa163f2a14b0444195e0b3f065f835156be20a6f5652aee25854acaa58f77825943c3ec64905ec966bc2e1a2be5053c70a9613aa0b950f31821c42d320d252cdd8e403594b3d7505088244418b67f5b052d8254475a1e4a5ee12a12941172b388c252c27558ec282252ce3950a5822217b704a787b3c139eb5f106a7879159c7235216e44af895464a9b2505ca9b70c3cc6087106928301c140e1607052d8796c1ab60b7b0fd39b52c110e0afb0bd3b0603364b084905a7825942e9e15e30af89da0cd7361e2905d89faeb464b0c0104ea833743cfa1fc17c9282d3c2cb209650bdd87eec2e9e0a5b0f2d857c411aa0bfb048382c9c57c5f925860082754172a6dc30f31821c4d376c125052d8316c2e760d411556827c41311c12586938369d5f720b12df12c27558c4a0b9536e18798c10e269bb7512836247a461f9904f882ba4feb5c62585a7825942e9e34a30af1857c4d735ea2584ea82e54db861e6304389a6ec1a4a3d23060382ba414b66d4ac112c5b3c16eede85353d77096191a8c25045c9a9edc84abf68c612f53c545d2314f0bdba0705c84b16033de26909618020cdd0ff48206418320a1904ab82c3c2f1e084f6bac87db41a5a0a8f5012b809617c6c1c4d012c27543ccae5c5064787bb4b38e5429608882edc2bee0bf70f47835156be21ff7671cb8f14181e09650b078578c11aa0865048382c1c14b60d5b06d3877ed29120a2304c278f16109209d505ca821c49e22665b06038581c14b60d5b0b9d87aedfc91f5c5c9a882594181e1e63612479717338a15f70421ae314176e1f6505b298e33338b09d50672835942eca0bb73a8d8583c181e0ae91d3e787162fcaa1c5ea78ace23838b0d2d536287db43c3a5d1d0f3b835dc19ee0db70b7b87bdc12ce0c5705db82bdde8b1a6c5866e82a4df98a1f3d045e8290c16a6175304cb832dc3f1e1edf0bdfb2915858a5d1d0f769e7c3858b9ac16d228324bf98b0c0104ea833741926bf450f7487fa410320a190f878593daeb2ca450bae857dc2fcaa8c575226e316109208430b888ceb43cf1a8c584eaa07042c06ff45052a879541aaa160f0ffb8578c128a5dd4ffa2e22152809bf45f3a28243c3e3e0a5f71ec8324c2ebaea450649a07042da69404f3a2c300419bab345043a879d412ea0d750f0b820dc2e1e16df05ef85f7dae71b345842482a4d688a171d044e85a5c3e6e0d8f066f876fc177ee6452e8e87bb503820a3f0b01b29143b9e66ed5b2c8a9b418b6165b0fad8296c3cb608db053d8351c1a4e0d0705e3b7585448a0c9304e9a221560920a5506aa834fc2c3e0c6f047a8578c17b2b56106d6859e4104a4146f322c275419ee1fe50649b2915548ada45d57885d75d48b16d374c26a917c48a0a3ee522c324c884e08eb29a385ccc13a62d14f122d1fc56cb1a245840087e25630a2d15676882f442fa217330baa836a43ea24df917706d11619ba0a9368c28348c19460aa30b5187a8c3f2e09b705278777c10021f89054eb2e1503825f8f0b01824fd7ec28f8558c282f442fa20da90fd487d449bf2fd0506c063e16192609d3444293bb4a68e1e5506aa836b4884e0d1f6a02879bc168e1fcf160c8cdd3970b1f8904ea8324c3dee1fe57fec9d68c2ebae98504e982b4d110a88f9052a879543f521733068f93c142c964aa30af8835cc2e8a090704598ee4c14b615ef0f1d88fc3d30b1f8958c282f443f521f517e426c6164a2a0d72e8c2ec215dd0a17970f5b8d8342dee7d431e63b7a162c067e4f18967ba161926e899289d820043f1209d5046e82f442fa2) (ReplayFast.packedGroup 6 0x3543046b9b70c15adef75f5ba82acc1616168b069587cac15d60db904dc8ee042e320a1b1bc585ccc2eb20a7305687add63ce61e1b06cd82b44124617c33f8574dd613aa0d5705f2a871346eb09d50604af5d5c38a0d56debaf2ba4af89dd758fc482755362a9695413a8799544ead9754c18857dc884e0aeb055987f9418164ca705db765d613aae0b948ba87db4d84e17e50ff2879dd37aaee58c8bac27542fca09d50ff28779413ca8e750fc487bdc3f9e461d1bab9693b1ceb9675057ba0705e6c25f08cb3ac7e258eca0b570bdb99bb42e9e0b4f0467a07048c3af3617c028580c13921ecf04e7bdd051d52094ed13ae60c537aa0ce6c13ac30041092c1b50620829043d22099106c8828a42c5209970fcb834b5f0ea1f6d050ebbad41a2df875e3dab5ed419ce90750b01b740418f251810573ba0556be216e6c83ac33759f6a0d172a1485c5ca302089705738c5756be2ea890b7373ed63f12171104b391874f939d7b5ace39109cd4f69a15068b71ed7376a0ce72ce39a9ed17ca0d16cddac22e413aac5b50b01b74042f06348d28c087b1c138e15c7057385c5c112e0a5b0f2d8356d6be20da7043385a9c2dce948957dc8d4843cba0a23194b716d613aa0cdd50da8345ca852518105738c574769a0d456decad7c42d7a09790fec85b9b436b0c8d77ec706d72d6a1f6d6bacb82e5c7b2a165775ad671d55e1aeb585498254c136effd90f7bad9250bc996b5866e82a4da66a0cbd055e8328c154616a304a98354c136e0d2d739a87f3d596af8e531e48580d03821ef70b5f8f5d42de2095d0b2d8b5941ad9acb5f05a8580c108681c128c0824fc3dee16af0f9f85afd9e6abb890f1d824ed6be2db15052d8796c3cde09290f6d82b6d6f12e788f05ac5c4c3e4e08a70bad8236c130e0b3b679a824fdae6a1f3ee79aeabc43dda1ef73ad18f48bae6b08f56b2482533ce6b1f892ce39109cd4f6093f057587cfc2c064ec90b5f82acd5f620c0b265387bdba66b1f89042482a4dd7aa0915068a82c542e2a1dd705878227c3f3ed155060082754119e0d2d72ecbc8d43dda54290f3b87a7ca302099f0f17835156be209af6b1a8f5d59c6a17831a4687b1c138e0a5b0f2d8336c13b6b78906a0baf0413e2fb88e71acb8344daa0a7b756c89553ac6b0cdd062d8596c3eb60a5b0f2d8236c2f8e15fb05e38d235791216bd0fecae0c3e46b0a9f0421af0d454da0c5b052d85a1c3d3e774904cf6f0d63f12a8350f3b9187413921ff3060585ccc15660973065982f442fa208016a60946c410a2b07106c082344135da8358f4fb20d613aa099f28d8858b42d0e1e8704c38361c14b61e5b0bad8236c3d8e1fbb0f93835ed1db287d504bc836d4176ae3e10f898224c14c684f0c3eac275419ba744f0bda8cc7b37abd1550fc47af563f1208490549834b509aa171d0f8e82274193a1f370bc785b7c137e0bc94f6a9671c884e0a3f047582bac62620d3f045f85ccc156608af047a858b5934a0973060585f4413921791340a85b3419ee17870fc38211c14b61e5b06ad8316c3d8e1e870b6d8f8bb3dab1dcf069fbab54a8520a3f5522b04a411ea2a6d05888316c14b60c3b06a382eb41b5a1e630f387ab5613aa81c128c0833dc115e08bf5522835156be2fba50637bd3545c1a167b0f2d82b6c168eb7897eb0baf05a051f4d58bc18d2343d8e0a5b066dade25d782dbc8c26ac300419bac95504a087fa410320a1904ab8213daeb2d5550afb82a3d3eaa81c10f768580c191e6f6d3ba487a3b3eab1f8904ea82edddaaa0c8f2a14946043d1e0bf75af8b6c543fee0929671c8d48473d609730b998350c11522c2544caab044181e0da70438b8f14ccb60a5b0b788257413a216d53a9a7b55613aa08430b88ae3143cf20ce951c8755563f12442705758c4c4151e0ab305fb8302d338a09c9380ab79a4176dc9558fc4b82e417c6be5568aad109c11d60aeb0b9982acc12e60c0b151d6f95618020849512a858c43c6209310698832dc2f021f810ae485f2416ae8465552a8302413120d892728950a497e1aa55862ba07042c0654294458828dd400a7749069b68957d8aa0c0940e096874a852f80526baa3093d8ab979550e285edd68aa94550f676d157044a314f7a7465156a852518104e78253d6be20d4f671c8d485b62a0929582abc1542e665d18f82ac2cccb58db0558fc482754152609730b998350c584a08a90ee9ab045132a1f5306d382d3c18aa0863052d9b70d229197958fc48275419ba0a9305218590c12860bcf057b927bdf00a5429059f94604197e0caf06a2ad7c5854a0a6f0f779f274180209d5049483255132a0bd10be885d442f223aa51ebaa66541a82c3c11cd285f642e1a0cb51b70666576f121e990b6d8b6845e1189958fc4825cc1ae617730fb985ccc11661eb306d98592c16961fcb068d8248c1652099d2f85aff8412ca1745398f65a56100208dd043a831d414ea16170feb87c3c3e3e0cdf0f6f8777c1a0208810f6e877755972f459066787db54a2abf15664a8797c17c6e8956c4a825db992b0a831b8082cac3e5617330559829cc16e61e1b05e88248c85da0ad0ec4ac3234455acb68f44ac7e2418120ce50f768797d0372d8f904548d0042e661fb304b99dc742fa1bf1584ea87995f62a1fe50ef2825dc2ede1eed0f2fa06e5b1f20895054a832546b7a3400fd8ac27b451020976ed8adf2743f119b158fc4826a41892e915043a8585c3fae1f0f0f8f8337c3dbe1ddf565cbd164199e1f6d528aa059417c6bf450672835942eca09770bf79b70c2edda51584ea833b411da0aed0f2f825dc3fcaa018f48ac3004109293e50620829043d22099106c8828a42c5209970fcb82f8d3c2a97656b0a678563eda67470b99823ac884eaaf1050e8345bac2b0d2d5fa2bff95642a0d17790a8339c884e6a7b4d0ac225c626217170b01bdd0415cdf2158421a1f63642b09d5066e9671ca8520ce728c085c5c112e0ae75af8835142dcee81518aeb7224194e0a5b0be38349c1b4ebc893570abee42d7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84960e6a3d342c52089706069db6c2e2dd9ad86008237419bac1cd0ff4820642f1e1e4f3ec7879e43caa29d57e5682d8d4f6209a4df56c2754102e1dd705878227c2cbe08cf054f85f9410861f8904ea859148c3aa5f571ec83584141231590fb687ccc196608b305598782c181609c95e5682514135e0d557e56c33449ff1bcade0e6946c5a982b0716fb8826bc16de0d55044a9b23ba95bfc2d0f76b90b43e3eb0ace256f073410ea16170feb87c3c3e3e0cdf0eefb22b7e9729d2cc456f02b42c8ad758d856c5915c7b1d0ade0e685915f91af90cd056c359dd131c0ade3968224414ce0a17064b82e5c122e164560e6b5cb411ce8e2d609475cb61172c1cd05f1a38b58731c72d8fc4ad4b411720a45705ca74b5ba5a0d49042b83395ce2209f30ef985ccc1566166b047582dac3c363711370e774b617c6ebd8ce96f07342c2e0bd70feb8337c3bbef458da96f0735b25a08750b0b82f5c3fae0cdf0eefb2a64199dd92d8b22b82e5845ab12d0673a60c51c5aefd8d896c2755839aa22d7f1687f44166e16b77ffc7f8b613aa17e50421bd8b43e6e0bbf5b2ca38b61ac2f90cfb16c33741526c1cd6516a8a64194616a3575a93db4164e1e5b054e82d1c9dda0dace516c30041092c1cd0b18878c41a6209b75446688b61aaeee58e116c345c186ebe58fe16c3235785b3b417de6a10b5c85af3cd0bdb8333c13ee0d57047387d3d6c91e42d8f748343c3e1ebb98c216c2915105a1ee905b38595c1a1e1f0f7ad482edb105bc1cd5fe6821d4182e161705eb87f5c163e0cdf0eefa9e637f9b0801046eb0735c4b215e90ef482fa42fd20d670bb38295c3cae1e0f0b87a1f361b1ee5f4fde6c7bb43cce085704bb82edde79a17b70522b2063e79b08b97ae6a8f343dda09675ce668f3611bac1cd52e6821d4107a0c170b0b82f5c3fae0cdf0eefab2e3eb9b0be70aeb85c7c1b3e16456398697361002f9cd0640aee63f39be8995dcc6e73613aac1cd0f768799c3dee0d7706db825dc2cee0c57067b85f942c8ab388e0e6c337415261f3d045e8590c12860b530ba987a5c132e08b7065b87e3c2f3e1edf0f5f85efc145a16450474b8b34191aaaccf566f0d85b5e1aacddc86835843fc20811057b82f3c5102a2ccf166f99242c7da2cd8600827542c7edaf15578823b4f9baaef1057b87db416660cb31042aee242e660ab30657832fc3b960a1b06058366c1a8ab5f10491b0a9414decaa5116b6c337f09a8f4d0fe882cddfe9aca8d0ff0b4133fe9b09d5045c85f8410220857061b87f9545d18f4d84eab1134117217e104088f56416661f330659826cc2e6608b30559836cc12e61dcb050d859cc1b3616eb4ea6828dc18ae66310ff292e045f6a70a10f1b675371a9a1dbf0f1f8d8355ed18d4d842482a4c6e2209230ae18350d7c9a171d0f8e82274193a0a3f067b998c41a7e08bf0b16830343b9aea11052382bd414b6dbc90b438820535b1be4dd7268327c77ea1e6551746b93613aa663128a788e45389aa2e90f3285ad43e6a09e50ff287edc14ee0d2d1a6b8a9cc16861e551dab9a4bc2c3217910602823ec19f60a5b0f2d87b1c3d0e20817ed86713613aa0b770fef82cbc3fca0d2d10a785d941aca08ef4af08207b889bca8d0ff0afe33f09b0c01066e879d412ea0d750beb820dc2e3e16df05efb5ce3a09b1f895fc687f4411920b37055bb4dd410adbf8d842482754f9ba0b330659826cc2e660ab306d98772c14360c0b06cd85badc71a0c290aeb87adc16ae223d40e885f94a29e23910fb68b695271b74cf17da78e36109209d50549bea34447a81d1049187db411da918d0b8e87c74113a0d9f33768773c19ee514f11c8831bc115e22d7069f822fc459af4d50b0f82594a2e216ef0bda98f7b231b09d5534687d3c2f6e514f11c887f941a9e094f116b87b3c139ec625671cba89410b235210fccbe4934d1b09d5639885f95b811fa8d8edf9f50c2f9e16f71b068580d0c41ca8df146bf2343d6e0bdf0f1fb04a42f9de28d8fe885f5c186ec12906ab7f23618020cdd5a46879d412ea0d75041b85c7c2dbed738da46c3004109209d54786858c43c620d310614828dc16ae61ed0bf2aa23613aa0cdd050e8c5749dc2446d0b5e8b0fdbe1a1e0d069982db4d60a6ae0ef86c33742d7a2c3f0f06b892469598f0ddb868367d63e9b70d84eab1c342fcac129051fa87138e1b1f8904ea8237419261dcf0b67a8ba43cca1de56a0287f94169e17b7230e8c56416c216e140e082ccc3e660cb3170085ccc11660ab30f2a8772c3c16085b06cd858d553c20a95043491013f21b3b415c86c20043f12dc0d064082a0411220ac9053382d9c2fce0a17064b87a5c1b2e0b970b0082c051fc2097306b982dcc3ee61733045982acc1b661e2b04758342c1456168b0f958346de41a091704eaac8343fdac4b904737c836447a2440d906cfda46e223b8115bd8245c3cca0ce50bb2835953a51dc0d84ea82374192693f50bee87f741a460b230b918228c10a61797055b87adc2c9e0a5f05ef876fc2f7e16dd0aee87a4c1b267d430b01b9fd411720a830641878fddfea1fe5048e95b6d7ed1eff58b7b9187419ca571d0fb682bb48f3a09a9536279fd62f9e09d50bf2bafd42dee9bf55e4c878fb37eb1eed2e747afd61812d3f5064683074fc9e590935ee74fd751721e3ec9fac200411baa5f504c087ba42bd21de905f485fa42ece0a570f2b8783c121e170f06c787e3dcbeb0a4f4902697d75dea08150ff387b5c2bae0d0f058f85c7c1b3e179f062fb47d563ebdf890fa7747d6b38e4427064f823ac2e661dcb1dfa8799419ca0d650bb2bf4a35deb08010fc4b75d43d021fd10b338595c13ae17d7059b822dc2d6e1e010b80829241a92a375042bb4dd4117209d50ff2a0bd43eda091d712c830db05ebd895061b91f2521ea2b7b05e882375d6ea0ab3058585a2c2e960d2b0f9582bac1b7209b9647aac2a41a326dc3061e8236415adc8f5ffba8ee0415a20a1b0b99829cb21eb841106b28aab415ae768313177fdd7deea) (ReplayFast.packedGroup 6 0x8910f48836442c5216670bb387f9c2c2e0a970bcb87e5c2c8a08e90516be4341ac2f23d068baf0b451029fdcf91ec3235407a096704eab07343fcaefd9045c899547ab29e5d0599832cc136620850b8b8225c2eca17330559836cc15cee03d04f38286c1b3616eb104082e54a29e1ec706a185b9c14b61e45047d87fe3c07bc1cd63ec680f6181217e160568339c3eda09ed53d667f77e43adb1cf7eef9f74142e170f0b8f82b7c17be16450516b82e3cfbb08dd0649b073527ba17dd0fee8348c3f260d970b22823a4145af90d06b082f8d619993ddcb6e85914145a08e96f2eb1774100208dd60e6826042bd21de905f485fa41ace0a570f2b8783c131e87cce2eefe4341ac289dd05f18305c17ae0b1f046fbc9b412ed89dd85f1b3b7523ba3b416f6e64777839a0b970f338245df21ac1290bf08239bbdbbeedd062fa6073ddbbe99d0b5bb65739dbb1fd105338575c2e6ef26d062b65b7735ba0a670f2b87f5c2e6e09b70b22823a5dcb99add84ea8337415260be30ff2a2d7419460aa304a982e5c2d6e0a4f062f8777c2b7e0b3d0b228275411d20a2d7c86bff641ac21f6d3ad1a7d74117208111eac89955c83aca5d0599832cc13660d650bb285ccc15660db3068f8e84414360d9b0b759453c3cde08d5163a67d7618021fcf6d8e8210c9eda0d270f938229c14b6175b046d8316c2e76087b04bd82cec171242dd0bc4827c589e18b5d8b22b8d74131e08e90516ae073c6bb995d41ae8ed059ab9835dc8ae823a4145af90d0408835850e3a1e5ee6aec28b43f12d95d0564823a5f21a0d61438ebc874122e08e77f2eaabc3b2bb08e958ae665761a3a0c97066f8591411d20a2d58aee97d41ac2981cc8aef0734182e0bd7058f8237d7cb9fe5d8fb6ba0737cbbacb9066777976185afc2ccf2ee397594b9ee5d8516a97d41ac2f81cc72ec300410921e9104c8828b54bea26551eac82ccc2e660a1b04918570c1a860a9d329d7297613aa0cdd0549b073417c60a2d74ceb82e54bea091d06b0a3d344caa3d590bb0a496419460aa30b51826dc3c7a16bf0f9fb592559520b330f99832cc2d6609b3053f85abc2e6608b3055987acc1b6616cb0ee58286c12560c0b04558366c2d5616eb049183534a29e0d430f378791540221f890649824b43fea0c0d0b3f821fc16fe1e9d04e4b37243f521635153982cb42e5a1f1506ca8314c3cfe0cc505e9825fc3ffe17ff05ff877fc2bfe09ff0f7f85bfc15fe0cff047f87dfc2efe0c7f06bf87efc15ea174d376d7a677839a0a2d705ca97d5e4da0d610f7ba3d33233b0c01066e87ba43fd20819050c82d9c3ece165704ab8343c3e1e178f0f27b8a742beeaa9d4d4eb073543c216030f4782a3c143a6826cd4ec323c1506a1e0d54ec7994145a09d56bac87f94176e09ed413678a761172889d4c1882754145af90d6bac835843edae49d06dab5274176e09ed7836752761086a3910f3c7927614f20a7b04bd8296c2eb6173b069daa275e4dac89cd44ec27b5913bb51105db62276191e0c2d7566aabc5785a1f6d0476a60c5dde20bf77c86abbc4f9ba0d610599832cc2e660ab35af88772c14360c0b06cdbd714bc49871de0e6832358252a2e8ed8efb075543a8b1d068b824fd6b598b1d86008212413aac1cd0616bce257732fbcd0fb6823b5623a1e9106c887e5c19cef90d57789f37582220b33065982b9c2e660ab306a2ad7c43b960a1b06058366c2dce09231166a9f9445adb11df08e82efd0fda1dcef08ec33741526981d065182a8c3f9e75a357788f48d77121f3f6088878ec127616af0b5f8296c3cb6b5f10f6d82b6c2d761e6f5bc49302dcf11aa1d854fb5074185aeaccf90ec2915443a0917061682045f219a21de60e8599c13ae16b7061b830b5e712981cf60ec257c185ae0b8e60eed07586c20a9f720e6d077c83ad41d854f830b573d9e41d8516b20641a2e093f7c0ec2f8d3039b81d86b38783dd131981de0e6bbfb3d03b084960e6822e55fda1fd104148299c3cae15d70feb85cdc17c60a2d7936a97b43f0aefedd866a97d35fdb87ed040a85f9c13ae090f0f8f82e7c17c60a2d7936ae7b30fdbc1cd05f1b04a5fbda348d05168ed05839a16457c86bd735415af5ed60e68325c122eb0b97e167f7b7839a16450516be4347682f5cd5056ad7b5ebdbc4ad58666d7b7839a0c97048baaaa5f859a5ed8424b07341852938d05ab6e7b6109209d50549824541a2a1715040b8775c113e165f0f3b87f95615a1f6d4fb68580c2c8a886d060082755839a1e9f41768210c691a0a9f0f638271c178e08ed052d8796c11b60cdb0afd87d6d50420db56088878bc133eb7895af883504135e1ed1390e60bb6119e4a7b040882755839a0a9f10408f5643d8e09c70599832cc13662085052d8796c2e660ab306d9878bc11f615fb04b98286c1b3616eb04919453c1a8615c304d7879143ff20b850bc885d443ba19f6d8f4faadb4153e164571ec823b55de2886d60e6a97d5822208110f178267c119eb5f116d2b38d4135dab6dd9b68233c2e22c1cd641a6cdb63f1209d560e6822e4148a886d60b6831254bea099f1eac8995535b20b330f99832cc136620850f4385ccc11660ab306d9878bc3cb60973050d859cc1b3616eb067d9453c1a8609af3497879142f221ff8e0b6c2755839aa5f504cf8f5644caa9ad90599832cc410acdc90b4385ccc15661e2f0ba88296c3f660973050d8302c13f6092325df8570c6c5209aef936c3025e0da08b905228339504da1f1f5e36609b7f85a8c6d5e36e07046e2216eb06d9826cc45b2a5f4c636c200411bac1cd043a8585c3fae1f0f066f8777c1a0208810f6e8797d3a5a0aed40dca21b61ac2a5f4f836f0735a95a9fad043a8585c3fae1f0f0f8f8337c3bbec8ad066767eb77d5a88ad0fb6a9eb42bee1fcf0673b42b41ac2164552fa69eb63f1209d50bf2859148c3aa5f540e08358414120d0918ac82d842c061f330659822cc15661e0b0f858232c181609c96cd6b82e5ab5a0d17049f828dd6b5b0a3f685c756b7d582)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd13d0474828b5f21a0d61519e8233db27ad13d040a85f9c13ae090f058787c7c173e0a5f5cf668cf610920a9360e6b44f4102a0915068a82c542fce081704eb8775c121e0b0f0f8f8227c173e0a5f0b2fba0743edae5d8ec9ef44f4102a17e704eb8243c3e3e0b9f052faf1b3a27b813d05c78593c2c8a08e948ce604f61802084977ee821041482) (ReplayFast.packedGroup 0 0x1645739e823a413aad13d479e85f94119d8f3d84eab44f43fca1e770516b64f3ce7b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 76, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h76, h78, h86, h93, h97, h106, h109, h113, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)

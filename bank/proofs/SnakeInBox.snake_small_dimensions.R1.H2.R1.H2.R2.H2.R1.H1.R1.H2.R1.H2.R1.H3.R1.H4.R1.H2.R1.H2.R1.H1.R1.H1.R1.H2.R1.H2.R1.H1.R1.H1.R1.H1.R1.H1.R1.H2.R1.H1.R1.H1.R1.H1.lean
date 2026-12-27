import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
  (∀ z ∈ ([(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1


namespace Packed34Bank.R2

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
  (∀ z ∈ ([(60,true,true),(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))))) (.fork (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 114909770817679)))) (.fork (.fork (leaf 97316510998665) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846089))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57728185999369))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 31339638464533))))) (.fork (.fork (.fork (leaf 64325255864357) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65424767508503) (.fork (leaf 34638307581975) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821735768226848834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 1646665) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 128107668906181) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 112713566560397) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 135804653068487) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4227341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407731) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13691347020))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670)))))) (.fork (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302))))) (.fork (.fork (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346))) (.fork (leaf 39193231434) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669))) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 44297167421) (.fork (leaf 44834103871) (leaf 44968337983))) (.fork (leaf 5489301) (.fork (leaf 45639508545) (leaf 5571231))))) (.fork (.fork (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021))) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241)))))) (.fork (.fork (.fork (.fork (leaf 122) (.fork (leaf 98) (leaf 10939883651))) (.fork (leaf 81922811273347) (.fork (leaf 91818415939715) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 92918464454791))) (.fork (leaf 92918464454789) (.fork (leaf 23641312026627) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 43433863553039) (.fork (leaf 113810124955783) (leaf 6107160603)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 21442960056323) (leaf 88255274378863047984037892))) (.fork (leaf 125906229502117) (.fork (leaf 31338833158153) (leaf 59927477723149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 4362575921) (leaf 54431396159491)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 125907840311429))) (.fork (leaf 56630151028807) (.fork (leaf 56629748359175) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566956385805480247430) (leaf 40136939708425))) (.fork (leaf 57730333745161) (.fork (leaf 121510062301325) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 140244250521373594172883144))) (.fork (leaf 51132995625029) (.fork (leaf 64327672045637) (leaf 143870437670901272314216604)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (.fork (leaf 16309330147) (leaf 15504007331))) (.fork (leaf 16309313699) (.fork (leaf 128108608643271) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 139104127590573) (leaf 140203773452495))) (.fork (leaf 62129856913457) (.fork (leaf 66528306045013) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 69826975162423) (leaf 136905775554777))) (.fork (leaf 136905641238745) (.fork (leaf 8389615707) (leaf 8523833435)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 4227349) (leaf 4276501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4227385) (leaf 4227397))) (.fork (leaf 4260169) (.fork (leaf 4342089) (leaf 4325715)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4260217) (leaf 4292989))) (.fork (leaf 4407695) (.fork (leaf 4424093) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4407751) (leaf 4506059))) (.fork (leaf 4424145) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 11543085067) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13825064971))) (.fork (leaf 11543085075) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 109962437656616) (.fork (leaf 109962706092076) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (leaf 16309092424))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7d703d740eba1b5c0b5d01aec3ab81aba055d0cae04ae805770f2e072e8197434b814ba025d87170317408ba185c085de005c1f9d07ce81e706e74173b01ce0ece836740b38333b8267006743d3a0e9c069d0d4ec1538053a1c9d064e024ef862702274013a1f1c0f1d038ec3638163a031d0e8e068ee051c191d048e8047078741c3b030e0d0e828740438383bc1838083a181d040e000e87fb60fec07ed0df682fb00fb70ef606f6817b433d813da01ed87bb03bb40dda1aec0aedf80bb073b419da04ec18ed0476c01d83eda0f6d03b60db6e0b6c036d0eb6835b015b432db04b600b6879b41cd80cdbc34d814da026d0e360636811b6186c086d003687eb03eb703d60dd682eb407583b5a0dad816b066b4135a01ac1eadf0756035686ab41558055a1cad832b012b4315a08ac00adc3e581e5a072d0d96059680cb61d2c0d2d0296864b024b7804b078b41c5a062c1a2d0516c0458385a0c2d02160c16e082c002d0fe683f301f34379b05e601e6877341b980b9bf867302734039a1ecc0ecd0366c3598159a02cd0e660666813370c660466803343e981e9a074d86d302d34069a1d4c0d4de054c194d04a68053079341c9b03260d26829340498389b831301134309a084c004d0fc6c1f180f1a1b8d05c601c6f8763036340b1a198c098d00c6c3d181d1a068d0d460546e028c1c8d0646812306234111b00460f8683c340e18361bc1618061a1d0d0686028686436090c010d0f068383018370d060506808343818181a040d860302034001a1ff40ff5f81fd06fd417ea03f41df506fac0be833ea09f500fa0f7ae0ef406f50d7a82bd00bd439eb067a027a863d411e801ebc3ee81eea07750dba05ba80dd61d740d7502ba865d025d700ba0f3a839d40ce834ea0a75809d071d418ea04741875f043a003a87ed41f680f6a1bb582ed00ed43b6a0db405b5c3368136a01b50f5a075a81ad61ab40ab5015a872d032d7812d062d4116a00b41f35079ac0e68366a0b35019a0e9ae0d3405350c9a824d004d43c6b071a031a868d41468046bfc3868186a04350c1a041a800d61fd40fd503ea86f502f5407ab8775037540baa19d409d500eac3da81daa06d50d6a056af016a0e6a8335409a831aa08d5803507d541eaa07541b55c16a806aa1d5506aa02aa86556095401550f2a839501957c34a814aa02550e2a062a8115618540855002a87e503e5703ca0dca82e5407283b2a0d95816506654132a01941e95e0e9406950d4a82a500a54392b064a024a862541128012b87c503c540e2a1b140b15018ac3a281a2a05150c8a048afc02283c2a0e15030a0d0a8285602141c15060a810506057040a000a87f941fc80fca1be582f900f943bca0de405e5e19e409e500f287b903b940dcb0d72057280b9439c819cb81390639411ca00e41f6507b2c0ec836ca0b6501b20eb2f83590159432ca096401650f32c1cc80cca1a6505320132e1c640c65023286190219400cb0fd207d281e943748174bc07483b4a0da502d20cd28269601a41ea5075281a906a9705520152872941948094a18a58229002943e4a0f240725fc3648164a03250e920692814961924092500928789038940c4b868902894044a1c240c250212c3048104a00250fe207e2f03e20de282f1407883b8a0dc5817106714138a01c41ec5c1d880d8a1ac505620162873160cc404c50c62823100317c3e881e8a07450da205a280d161d440d4502a286510251700a20f22839140c88348a0a45809107114188a04441845e084400450fc283e101e14370b05c201c2876141b080b0b866102614030a1e840e850342c3508150a02850e420642fc0908310a088500420f8283c1607041b05058280c10741706820282864141208020a1e05838101814340a0a040205e1c040c050202860102014000b0ffc07fc81fe437f017f380fe077e41bf205f819f904fcc03f03df20ef9037c0d7cf82be00be439f20cf804f90c7cc11f001f21f7907bc03bce1b780b7901bc875e035e40af30cbc04bc805e43cf01cf3c0cf034f20a79013c0e3c831e604781879043c801e07ee707dc03dc86ee4177007721db9836e016e4337209b801b9ff0f5c075c81ae43570157202b9872e032e4097218b808b9005ce1f380f39039c86ce02ce406730e9c069c814e432701273c02703c720e39031c0d1c828e602381c39061c810e060e7041c001c87f641fb00fb21bd982f600f643bb20dd805d9f0cec04ec807643db01db206d986b602b6405b21cd80cd9c09b031b208d9006c0fac83d6607581b5905ac80d60756783560156432b2095801590f2cc1cb00cb21a59052c012ce1c580c59022c86160216400b30fcc07cc81e6437301733f01cc0ecc836640b3033320999806607a641d3206981a99c153005321c99064c024c86266089800990f8c83c601c6786c602c6406321d180d19028cc3230123201190f0c070ce06181a19050c8086070641833020c0c0c8206400303fd3e0fe807e90df482fa00fa43bd306f402f4867a413d003d387ba03ba40dd21ae80ae90174c39d019d204e90c740474f00740fb483da40ed036d20b6980da075a41ad205681969c12d002d21e6907340334869a60a6802690e34831a011a7f0c340434801a43f501f5207a986ea02ea407521da80da902d4e19a809a900d487aa03aa40d530d54055480aa439501953c0950315208a900540f9483ca607281b29059480ca074a706940294864a4125002521e29838a018a434520a280229f0e140614810a430501052002987f203f240f921bc80bc9c07903b920dc902e40ce48272601c81ec9076481b206b2782b200b2439920cc804c90c64c119001921f4907a403a4e1b480b4901a48752035240a930ca404a4805243c901c93f03240d2482924049038920c49811206124109200481f89c1f100f121b8905c401c4876260d8805890cc482620062787a203a240d121a880a890144c3910191204890c440444e00881f09078481c206c24161301840e84834240a103213e090801090f04838201824341305040104870241810081386020202400121ff00ff103f8c37e017e203f10ef806f8f02f80cf8827c403e03de20ef181bc06bc415e202f01cf1c19e009e218f10478007887dc60f7007710db882dc00dc7f875c035c40ae21970097100b8c3ce01ce206710d380538809c70e380638811c430e010e2007187ec03ec40f621bb00bb1e03b01db106d8816c066c4136300d80f5883ac40d60356382ac00ac439620cb004b10c58c116001621f3107980398f86cc02cc406621d300d310298c3260126201310f180718e06301a310518808c070c4186302180c18820c400603fa3c1fa00fa21bd105e801e8877460dd005d10ce88274007470f68076881b4435a015a202d187340334409a218d008d1f803407d441ea207501b5105a8c06a03aa20d5102a80ca8e095001510f2883940194434a3052801288714418a008a3c30a010a200510fc807c881e461b900b9101c887640364702c80cc88264403203d220e9181a406a44152202901c91f0648024886244112001221f1183c401c4436220b100311c3a201a2205110c880488804461e100e1103088684028478084070441822041018110408c00203fc20fe103f00df0e0be003e10ef083780178433c304f000f087b841dc00dc3f86b802b8405c21ce00ce10270c31c011c200e10fb007b081d870db005b080d843ac01ac2056186580258402c21e600e61e06601a61053080980718418c302300c308218400c03f4383e801e8437420ba003a10ed0c1b400b4219a104d000d0f87a803a840d421aa00aa10150c3940194204a10c500450e00a01f21079081c806c84164301900e90834840a403243c124002421e2107100310868860a2002210e108308010870c100410800843f801f8207c186f002f0407821dc00dc1f817006704138201c01ec10760c0d8035820ac101600e60e0cc004c10c608230003043e8307a003a086d0416800683c3a801a8205410ca004a0805061e400e41032086900290701200e2083104088030820841801007e041f0207801b81f05c001c0876041b000b0219818260006043d020e800681c3500150202810e4006408120618800881004087c003c0781c006c04160203001d010680c0a003202090100800f00e0e0006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30e98600821f414b226690b838221c3bf608070afd85f9c2b4e080304dc8770c12820cd90410830bc2c9a1fa30eb68c7424cd30c01043e8f184575209b90ae1832bc6be21dc104a0857ec3ff61dfb040385c5c132e3809062e822ca5753087d04018305c3c0e1607161487bb42dda151f058f85e8c3c2615bb0545875ac42213aa990b0832bc18e236510b76823f4163e3df1051d4e2a610021f830f5c823f4195e0aef051d87a2c3a960b6b05f5895224653087d046c87b64185e31d105318547c70621eed04018f5c4585136298f6c85b647453080304dc825026453171b0f098762c2f752c298600831c414e21ea104a087d447fe20c2e9fe4c2f0c552237c986578a3247b92210912248b84413f13dc98600821f442121e5d12248e92413f20aef04dc8570c16ca0a6f0b6c8ab26128232c98afd87fec3bf608070b8b8265c7193380904594a32650920a030b018240c100221091224827e415de214905458552c3ad61deb12a4ce844108a09a50e90828c24293166b0f7585414104a259106174e9261802087d18448200c2b422c498bf38d12642a20cc89224c5ae43d7230889424cb8241516166b059d89a244b420a3b0f458752c16d60beb1d0882114163e1ed10b76831c42e0e34810efd829642fce25b09344c548c3f06084306218c224188a16b90bb582bbc2b1617eb0ad24c2261802087d10848797413f238b1040182764170609410afd87fec3bf608070b8b8265c621338090659484263cba35b09f04c29746b612e098eb5830ec11fa08430b218311264131e610fb0826027813380904da4b0262f7634098f1a8762c2e35380985598222c4011300996408205a40131f0b0a794ffc6172208d11ab8882424fe315bb0f094efc67da20b0495f8c7a2c3cd533f18b6c87b6466e13df18f4582dac422135f185d8829c43da208450eb582dac15161e8b0add828ec2c261e131eb085b8c163d3cf184038541a59e31ec90b8387c1c3bf617fb0bc382f1c3f5216550f824ddc61802087d066c82b6466e3094104018f5c62c0e1e07060b4d5c62a3e1dbb053187a2c3cd60b0490b8c200c2e0e2e718efd85f9a6ce308870538499c62e7236509d38c7b742cc52a71847e8c9c615160c3a9138c7a2c13d53c718b35879ac15161e8b061d876ec11fa16130aa18d9425f630c8b05458312a4f630a59066c830bc676309050a828298c3aa12db18f7c8d6c647223d3092d8c200410fa1d451d0882114188a0a310ef1874842a0a0c2f056c8236410060a6f0f5c8f0c415dd38b1860087b242fce0817060b877ec100e1e070b8387a1c108e16071d184f4c618021ec90fa38331c158e1dfb04038281c2bf6178704438761c74630941066482b242b822d509e18c2d9413492c31851d87a2c16d63e109c18c20043f0608fd0657830ec14760a8b0f458792c2cd61d4b05b582414108a3a110ea882804146129d18efd87d1a63a315050f098fb463cd61e8b0edd4db462a0609329368c7b243ea21ff105d88321410321fa905fc8311c140e15c69468c30043d9217e7040b8305c3bf608070f0385c1c3d0e08470b038d2825aa31ff110504d5461186080292a8c7a24199139518545877aa52a30ac90bf3885463bf61e869f28c238c195d2e51847e8d94611c626518b09831142b7632518545875aa44a316e306574f1461802399104a08858418e21eed0b768547c163e2fa10add82a2c3ad621111ac888e463e8e314116c8c77ec2f0d3591855187be24b2308d905374e64679821eed0b768547c163e2fa10add82a2c3ad63b109548c7514195d32918bf38205c3bf608070f438211c71230cc91448c22243f5130918fb1823f241231f510468830bc2a3e0b4519a04ec462bf616071e60877ec3c0e16ed0fa38305c163e2b610f7c8844610723e119d08832ba5c230aef05b287b6414dd3a118ea285b8c18893211843e87a243c1a0cc90f438261c3b0e1dfb0bfd8281c2fce16a705638769c56c209f91810879343dda17830b7a4d7861802170704438d2043bf608070afd85f9c2b0e0cc715b08332415921ef90be085684128134e18600875b478c23cc10b83877ec2fce2b611bb0cb484604209409db0c26e410052b61843e8328c2e4608029eb0c2bb42a3e0caf0bd18e58611c608fc94b0c2bb46301316194308584a42c315311130832bc163e26618eb585b8c151632618add8584a44c31ed115d04f1863ada0b6d0bb682c7c6302151e9430c26343d1a1d7504a1823f25f4316130f0987d8c2f4608fc95d0c54c4195e0b1f0b71859125b4317071ad0c77ec2bf525a18be18308c11f929a1860087b243e8e0cc70563877ec100e0a070afd85e1c110e1d8718a08d28619920ac904a087fc43ea220a18fd48206417612f218bfd8241c184127218b64855743aba0bbc9990c5b24176617b30e944b48618023a2105648561c3b0e080705038221c3b4e0a7105e08553274430c010ae087f0444430a7118e08553258431ec90538831c415a209310fd44c08618022dc106648561c3b0e080705038221c3b4e0c7104d0825325b830c010b508768473830c7104a68c706110e21c184038569a7d83087d0f918748c100526c1860085c1c3d0e0c710b5083322798315fb0ffd877ec100e17070f438211c41830cc905648bd063d920a71063885da410321fa899a0c5db414c61e129ea0c7bb429ea154c9aa0c7db41246168c9ca0c228c1646080298a0c30043d920cc705638201c140e08870ec383324159216a1044482ec42ed21fa89c20c30043d0e1f470664827e439f20b230ad0825045703087d0afd8581c3bf61e070fa38305c13f208a304014c60618021ec90638829c42a621d311d40c234415a2328184a088a063f521ffb1640c201c108d3481843e85c1c110e1dfb040385f9c198e09f90e7c82b0c194608029580c20042d920c9f0f2f87f7c4c013501843e82acc2d4615a3044285cba42030c010f6487a4413220bb09300c26043a52098b0ac5828aa440316c90617874bc3a513401840085b241916082b04c08217c3a51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230d96248fb027a1b0801043e8d7d4198a0caf06178cfd4199229f50f438561c141a0b8d0efd8201c163e17e7044385b8c100617b10b098300c172215bb1e388241415161e5906458260267eb16090b4482bbc18722eb49afacbbd4171a39f58f448a7d6199217a10f43877ec3a0d2ef58600821f44d820c710efd8221c2fce080704018561c2b4e1e83066487684149920f58f6482b146bc234e115b085f9c102e38b10efd8201c3d0e26c104238aa4419921eed10b0822242a3e0bb111da87ea274eb303505108b1d42e9e0ac516d84b1d610fa174510da82bbc2d120cc90f4382e1c3bf61e070bf385a5c152e33b596da8200a476b0b9106688b0e25b6b0ab31c04832cc11661f9318dac334c29e521b58bb28b2d44aa12eb58400826943bd60beb054587a2c3b56168b1cfc4b2d610fa1e870ec382e1c3bf60a070f038741c2fce16970ed382a5c10063d4106018547c2eda313510b087a243c1a17a0989ac2004104608fd061d824ec70120a8b0bc5832cc3dd60b8b0b498314c13020a6f0aac82092606b0c01043e8b6546b6238b10f7c8200c2e9e0c030ba28e15452aa09410aa08b4843ada1eed0b768547c163e348505778cd545eaa09a50ad2858242ca634d5866487a1c170e1dfb0f0385a5c152e38c897aac2fac44f21e8b0411828ec11f933558400824e43c7208fd04c089556127639558bc582e2a52ab15fb0ffd877ec100e1e870f5385c5c132e0cc9043e8cb2470120cb30ec1822743c993855860085d9419ca0aef053788e5412821ffb1bd28ae56100e09971c0448e561812248505644b65610020c010aa283314158a16b50657830bc2e9e3f650b1c828e418720aef1a8a8af9410f22b1504a08550413020c8b05458792c2cd615bb04828cd043aa12b15843e8581c6f4a1e07060b8200a6a2b080106008588c5c120a79047e82a2c1476093b0b3587a2c2f1609050a8282dac17160b9105318778c1302151f0b22855043dda1ed104a08b6842f612be58600821f475ca154104a0857ec2c0e1dfb0f0387a9c182e08031ea08547c2eda31f89d72c200413020c8b05c582a2c2f160c4b0ed5824ec2dc208fd04ac853e27ecb0c01043e885943d0e1d870efd8281c2bf617e70ed38250410060af51ea08f5142a992165866482b242c12326518d28269471720aee9932c30043d921765067282bbc14de386586448a19610120c09194048196108e16071382825026f4b0ab30afd87fec65921dfb04038334c2e2e09970a7987e4c196529a596c887ea2634b08010ef582fac2fd60a8b0f458562c3b560a3b05a585dac742208450622828c42c4208e3047c8fc962c4608fc9792c30043d9208391f628b7146c4a0ac50edc82d1c2e8e1dfb0bfd87a1c17f61f8706648b7e415913625843e8cc647162174f040185d14688a1765067282bbc14de3bc50f4382e1c3bf61e070b4b82a5c5c893bc586008332415920c6506048ab225b8b25c51c588fb024b8b0ac50edc85d1c2ff61fe71f604fb161802087d0ad082e8419921e870ec382e1c3bf60a070f0385f9c2d2e1da7054b8200c5c8a15450662832bc185e3ec11ea0825347a8b151f0eb685bb414c60b1f1d0885b8c3ad6327905094b9166632174f0ba28d11419ca0a6f1f608e02418a60cb29a22c300410fa2c0505e18208c2c4608fd051d87a2c16d60beb0f2e8c414590a15a105d0833243d0e1d8705c3877ec140e1e070bf385a5c3b4e0a971542c200c70121e4d0ec1832ca590b3d051a42ce2e4490b1e8705c3877ec3c0e1697054b8e0243da608b29382c7b2419920ac9064487fc43f513d05857782ee4134a0b470b048d122520b1e8706644c4161802087d0ae18cb24540a094119028b482540b30211902c32bc2dda3a11058f4b01643b23af90b838221c3bf608070afd85e1c2b0e27f89bfccafc4175527f9852e8efe618021ec9066482b242b422df984a087fc44bf30a890fd44e7e611f228590bbc4c7e614c6334118e8856ec12b22a70937cc30ec11f93af984008300410fa3c611dac8d764687208f90bbc85d0450f21f830a7e8770c6cf20a711614857ec3bf60aa70f5385934178216f518c085b44163e0c2f04ac8b0c411f936798b7682c7c195e26611d084c9e6151615ba913cc77ac17d60a8b0f45856ec14762fa0943cc200418023c390f7685bb42a3e0b1f1d2c858842a4230b9061782974697209410afd82fec3ff61dfb0bfd8201c3d0e17170ba38265c19920bb91c0483194116534b98fa88d7c4195d38b984c482974199130b999a088e642cb209590add876ec2f760a8b0f458762c12b6175b061d85b2c19b6171b047e85fc43c6a1f630fd682eb43d7a16bd0b66888e613da091c9e1ccd66458512c3991cc830ba68731dab0bd582a2c2b160c3b05dd8584c3c263e51047e85e8c3f46151f06178f7663dda2dd98b68829c26bb3087d05618836449b2098304014876610020b190f1a8546c16360a8b0ac58322c2f5608f9166cc59842ec20980926cc21f441b2080305418b66241b30c171c588781c109a160716144ed6618020a210f50831c43dda16ed0a8f82c7c72b33a590bbc876ac2f560a8b0ac5830ec17762fa09d2cc200460b22fa1061d824ec1516178b0ed582e2c573128598ba08260260b308010add82eec1516158b064585eac573309810ba0823e247330a631df88cd025b3331991accc2fec2ff617470edc4a66613120cc898ccc3004585209410f76821342a3e38990efd82d1c3b712299860482b24184209870bfd8241a71331e870ee383324159226d10604830bc14de0a630b2c8c74266331fb91fe482a8c55223be9160c8886414de3e191f04827e27c330a59120c87b643bf617071e308aea44651221985b28912415dd2c19843e853f47b9124198afd8f724180209d90f6c8250414de16b905b282bba77d3087d12748e2a451d22ae90b838221c3bf608070bf385a5c112e08031c0482e0c18ba0cb29d74c2a2c3bb52ae99e308eaa4611122e985458762c187617bb17d0493a6180630e91474c842413f1) (ReplayFast.packedGroup 6 0x1d310efd87ea43b8e2cac9c29c5fe4162208011ede854d42e6a0cb5056285ebc2b9e3493041a828d4483a082b051582a2c2b161dab0b35858ec50da24230f2c85de429f216390ea0823f43f4617049a49c30046146333d1a018f38c5d8615410f2c825042bf60bfb0efd85fec3d0e154705138219c12ce0bd9130985ec43cda0b3d11464b84e3a521cf10aa44984e3d921eb10e98874b4165a1fa90b3a821a411d23fe30bbc830e471721fee9ff1c5b243b560bab0bd582a2c3d16158b0415875ac18761d7b0a9d82c6c3a522dfd0baa858e43c6a08fd0f4a87e8c19061f6f0b498229279c70c010b6487b242fc61fe31d7e8a1b42d7e0abf0aa08796418760a3b0b1d87ffc12820a8b0f458562c2ffe15fb0b358546c16d60a2b0bcd82ffc3bf6174d0eff8551c197e15ff05ec827fc2e7e1eff0b7f82bfc39fe14ff047f87dfc16fe097f053f821fc2f7e3ca30bd887b443a62207d0fd4825e410d2153f0e9487afc2eaa15bf0f1a85914180a1d3e9e51c5b241722228d0b8285ba43b2a1d289851c7b242a620a0d0b368799c3ace1dfb050385c1c128e17b1056887ea411120b3d0f0c4a48e180217870fc38211c3bf617fb04038219c12ce1ffb189e8f08e128215310506859b2484708010a8c874642faa0a35120e8ac0410560c2b0515828e415161e8b0ac5876ac16d6163b047c85de42c4209591cb0879125d8708010f648d00c5906333d10c187b443d621d310fd4821a47c86098115808322c2d16098b0baa82a2c3d16158b0a8d856ec16d6177b0f1a82e5410e60ae30609828142c893e438b64828e47f0617791fb6876ac1516082b0eb5875ec3a52207d0baa82b8c3c6a0b9504394fe0e18020a590b2c87dbc101229830efd857ec12821cf50e968308479e20a6694c1c7a1c3cba0ac890c1c30042f6208d111468250417f617fb04b382cf43cd93c838bee821ca590708010b6487b24144215310506826042cda0c8b04c58799c1516158b0efd859ac2a3615bb051585dec2e0e17b105c882b443f5216e90e94876543c6a1f5504398318c18260b8505824d00e19ca17650ff78797457fa1531050685a242cda0cc910a88799a57fb0c01125687a1c5a7a098696fec7ac440fa1d2d05f18f7b415c61675047e821cc12b2159306414ebf610020c0105e185f8c3fc616bf055f87ffc2ffe0bff0eff857fc13fe1eff0b7f8f8f47b7a17110bf0858442b9e0941143682fec3ff60a3b0b1d824ec2ff608070f458562c2f160967042382dac14560b8b04c0820342cda17af051c881f62d921ec90f68874c43c8a1fa90baa821a43a5123bd9d5e87b227b7b1ec9195e854c4141a166d0f338259c3bf617fb0b8387e1c63023abd844c82a643f5132bd860087b24667a3181044c82a64451a1fa90bc38211c3bf60807043387fec3a5a2b3d8e7a82502667b0c010b8387c1c5a7b1dfb0bfd857ec18ce0941189ec73d411a21d2c9f1ec200418020ab5065a82b142f5e15cf1436830ec1476163b049d82a2c3d16158b0bc5876ac2a360b6b051585e6c1716241d0ba682604197e0a21051c82bfc39fe14ff047f87dfc49ba09410b08873d411a21d2d063385fec134e0c5d0aa6493762bf60bfb0ffd877ec2ff608070f438219c2e8e09670423876e43e7e1d7f0f3f829fc10fe17bf1b2e876c413621d2d0ec6859b26cbb2c5d19ce833942eca1e5d06648a8b415912c5d840085b243d9216210f22855542eaa1e5d066487fbc3a520c89043487ea2673b153f05bc87afc137e15bf0edf82efc3f7e0c7f0b3f855fc2efe08bf0ffc820143c6a1d3f0ec287ac4167d2c9d86008f3045a4209409c4ec5b242b761dbb054587a2c1056152b120e874a412a21d68998ec5a142e6a0c849e8ec336413f12d1d854585ebc2b76291c9c8ec2b142b9d291d8f098584c3f460c631d0e4b8761516174b0558498763da615649d0ec238c15c6321d847e8887610e6163b0ac585dea683b0b850efc490762d9215190e8c874a2603b082b0515878ac1516158b0bc5856ec2c7608fb16f648fb63bf231d09ef6c238c2f5d2ded8f098584c3f460c6314f6c23f42ec6087290f6c2a2c3b5614f89776c32846a8136ed8a8d85c6c7eda0a8b0ec582564187617bb047e8238c2c2538ed8f4a859647eda1e349076c5b8c3c893f6d8a8d82c6c1516158b061d85eac50da177891b6c9ab417753d6d8ea285eba5adb16c90b358546c2a0a1e350efc8755414d61d290ec5858aa4cdb0a8b0a8d4e9b650da2a6d99388546a64db0bbd1136c78f43a513c6d85458766c12b60b4d05d64e1b616a208b09436c208c7e49306d8bdc85be240db155305d24feb63d160c5a97d6c776c17b60a8b0f458766c18b6174d05164f6b63a5209d104c04d6b63da61e9c92d6c28f4153939ad84068777c5d5a0bbd051e8eab25d5b1ddb117487f6a4d5b158b0f3d4eab63da6169c9556c762c3fb532ad8ac585f6a455b17790490853e2595b165505424d2b6158a09f89256c300419920ac9151689b34665a094106048d21418dd3b2d8aa68acb63bf61ea69996c21f42bf61ffb0b03877ec100e1e070b8b8265c182e080316da8e02419660c5306374a8b618021ec90fb78e1943fdd2c2d860087b2410fa0ab30f898224c15260cef060f8af341992386505644af3618021e8704c382e1c3bf617fb0f03857ec2c4e0a9704a085ccc181208b50f9249b36551a2acc9d66c7fb43ad12acd860082b24519a09410604831bc4e0a38cd98048fb02519b16071866c781c182e3ec09fa6c20243f512f4d860085b242a5215150e8a82c542e2a1f57066b87edc18ee1d0f0b878287c2c3e0c9f0b4f87a7c17920c2917928e9d4178620f50ba785d14691a238d0bb282bbc7d8217e7040b8305c3bf608070f0387a1c40c9238d918685824551a29990577832bc187231a504d24863619160b8b054585e2c2b76093b17d04aa363d0e328d8efd8b232451b0c011d4087b22591b17e71f604d23614423b0d138682db4163e153105068a7d467ea0cae9386c85847a193b0d8bb282bbc2d12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0ec5830ec3af617bb0468830043d92258704a0857ec3ff61dfb040387a1c108e338705b487c643f5133878f648797419920ac90bb4897e24b0f16990f2e82b446af61e0d04a682f0c5bda29ba9343c2974450e29ba9543c2a2c12b5328792fc83322450f1699046882b446af62b070efd87a1c19922f07054488a325e0f0c01136087684158a3a069583c30043d9215fb0bc3825043f5209310444833242b0e08070443831c4158a3a7b1d03c573c2f5e094d05e18901a780f088706648201c2b0d2407948e856ec3b760bbb0bdd82a2c3d16158b0ec5820ac19d61deb0f3585eac2e36277b0efd87a1c15920cc90b0488bec2cb21e95067285de4120a09850f1a48bee2d8a28fb1516855541872176504d24a3ee144216890ff78555418721765175a49dee2d921ec90bc387ea42dd21d290aee8c2aa6af70c010f6487a9c3b4e1dfb0503857ec2f0e1d871c488250274f73abb06004a9ee70b6327b86458262c17160a8b0ac585e2c2b76177b049d8b7b240f70c010e7a857046f77154d05648eeee3b4e0a070ec34ceee151625ba91ddc5e7461753dbb85458762c3fb625bb8bce8b8cc637529bb8b6885cba63771fbd04ee8faee74b617bc975dc7a9c6b420940935dc5e7440353abb8afd87834128132bb8eed87f6c15161d8b061d875ec2f7631ea945dc5bc43ad130bb8b648b8cc3f7a17bd04ee89cee3c7a163d159dc74a410e61e2b0bc5823ea5a772cd904004d4ee55d63e6b0f0a8d56c156a16b51b1d8e4725c771d4104c04d8ee180216c9066285cbc2f5e2cd31e2d8219c18ce0a670efd85fec100e15fb0bc387c1c130e1f17058b85ec43da230db148e856ec1516082b0ecd8256c169a22db0e948956c128215310eef85b8c3c7a17ac916dc7b2410d215dd0fd487ef41032159d06644c36e3d920bc30f2e832cc19920ac90529820647e99335b847182b8c7ab708fd05d1821ca6ab7229b1bcd4956e3d9216e90fd487fc414ba0ac89f2dc78ac2c7a178b047d821ca74b716c90415875ec44b73c330e944f16e3a5a0b2d0e7a85b744d55385b8400831843ac20980902dc319c2ff609a697cdca2441281379b860085cc42d320a710f838ccf42ff60a210ac082f1c18ce15e70596898cc2dba172f13558b34c2fb615e10ac58592a453708010b64832f42f3a201b1e0d8776c1516082b130d829c43e0e333d0bfd82884178e0c670af382604165a26330bb085b74187a172f0ae7821a470961d28930dc902c477a0b2d0bc38886e3bf608669e0dcbd4c43d60867120dcb6444779381b84008558410c20980900dc5b241916098b05458562c3bb60a2b0bbd8b8cc3f7a17bd1af5c88cc3a5125eb8f8c832643f5129eb8485878d263d725a116f6487ae5ea60c670bfd87c1c14e126eb84ee8ebae3c1608729575c2464483a082b0515878ac1516158b0bc5856ec2c7608fb1cb5829c43e0e17fb05e38319c2bce26330b978b7b417861e1519f94e5ae198a0ac50b978fd4c2b9d3e6b860085b243d920cbd1c79874b4165a1cf50b6e8d8ac63561d6513558776c1516082b0e94821a4187a09e70af3877ec2ff615fb0bc387c1c12821fa91205824c42f6131ab8f0a8faaa43570b9d0fde4faae795633f3115589aae3f7a159d1f95877ec615522ab91a58e47279571f8d1f95877ec6156234b05518573a61570bbd051e8b4aa7e571ec9065e87a1c5655272b8e948ecae2de215489595c279c187a0c99047482b225a570c010afd82d9c19ce09410af6884ae3d121e0d054e4b8ae2ff609869b15c5ba44a96172f0f0a89b2c198a2bcb1fe58573a685708010bce8552412921ef10f04826027f970aa319f94bf2e178e17fb046349f2e129a288b0b364af2e3d92234b067287dbc10aa0a850ee382f1c3bf617fb0bc38261c3f520c991a3949b2e18021fbd05de85674147a1e3d19458777c2b1a0c6d04b38559c2ff6080705fd85d9c2dce09410af687a241539234b8eed82a2c1876286d15994952e48163a4b065a8f6f43bbe1e3d05de8b34c2c2a15ce9d25cc22c709615cf166987ef42b3a328b05e18d74a70970ac51ede829c43bbe08870f1e8201c177a0cc70eed87f6c15161d8b0eb5830ec3af617bb16f682f0c5fe61ef90ff7820e43aaa17af0418883b265170bbd051e878f43bbe348b8406831b4129a288b95968799a61172df305e18902c421615cf166985d943f7a1fef0ace8cfcc2d6a350b9c5c87b4c170e08b30f0382a5a42170ac5053885c1c110e1dfb0403857ec2f0e1587066387be43cba3bf89205c32f4153223bd061e85e1c3bf609e697f9c221c667a08070b5c8afce198e1ef899f9c79742d323df398108b2725be722f30ae782b147b7a1ddf0f1e82ef47de71ddb0fed8dbce15161d8b061d875ec2f762dec9179cb34c177a1e3d0b4c8d00c3bbd38f38f648219c18ce1dfb0bfd85e1c3e0e098711de829c42f620cb5066282b142f5e172f0ae78c1cc2dd217550fd48c9cc15160c3b14368d1cc4ba532738a8d8d1cc3c6a1e9512394d1ce19ca24738fb78797450e7080905644c1ce2d921ec91ad98a1b42c76158b0515874a410d21fa90f2e8b6ce10320cc89ad9c5b243d92291d0add82a2c105625d30e9485d9410d21fef0fd48797419120cc89e59c25242bd217bc9a59c300413f21ef90b6c85ae4128120b38e9485e4413012f33860082444102209409d99c57743ad12b338bed87f6c2b161d8b0bd585eec11f214f90f098584c2a863e338581823f25c67179d0aee87ef24c670cbd05968b2b4187932338fc882602446709dd1e19c24f410e52c3385658af4a686708010b64830ec2c76093b05458562c2f16174b051582e2c57a70cb1055887e4418a23dac96e9c318c10e535d3968e8974e10020c8b061d875ec5bda0bbb0ac585eac29f208f90f2c8256413021539047e4b34e3bb61fdb05458762c18761d7b0bdd8fd4e50da2dec97a9c2cb42dba27538bce87ef276a70c010f64875b416da176d0eef82b7c524623bd1c2985cbc2da20cc51ede85f842c22333d04a0821c42bf6) (ReplayFast.packedGroup 6 0x941066382b1c6cbe1f5104038281c2b060887064b8a4ba49bf087d1bb88200c13f229d10bf34fd7e3bb615bb05de832b414253b5f8ed185e8c10c6365f04fc87be46ee208390f5c82ebc3f0617ef0ea285554593d365f860087d1c118e0cc70efd85fec100e15fb05e38221c12821f51066c8fcba40bf0a13067187d8c10e63acf047e8ae7e2c060bf299cfc300410fa0ab31f0f825042bf61dfb0fa38545c2e2e09f90f7c8ddc411b20ad90ae18cb243e661e7305294b27e11fa3a1d051d858ec3d16158b05b5831ac5e3f15f906224dc7e10d61d6b0ebd857e410e6231f8571831127a3f1ddb05ed82a2c3d160c3b062d823f42f460a2c9f0fc7b2415661f51066c827e4118e241f0bfd87c54152a0bc70f824907e18021f470663877ec100e15fb0bc38221c695d27ef92d0830ec15161ddb10d548fbe3d6a08b29ef7c7a142b060cb29af7c2d9c19ce15ed064e4a7be2ff60ae698f7cfeb417b521ef84a08fbbe2bf62eef8ffd8581c3bf608070f0385c5c132e0c1714774b3be4b42085d1277c30ec75d21fbc9477c21f4156632c91c0482b4c11a60cb31db7c200c56df1f930a794cdbe2d92322f17c7875ec16f6177b0fbd823ec15161e8b0ac58762c2f16174b04958216c2b761d4b05b58262c2c760a6b0f158284c50da1d2905018298c11fa15f90fc18590c745e240f051087f44765d35af843e82acc19ce17e70b4b85a7410063809046982b6429e609f90fc982b1c19662caf85038325a695f094111de87d44176128af9e8e82502615f094104ec8200a7e5f1e850f9a82ec26e5f17e7040149cbe3bf617169d97ce0bc2a9e212f0b0a874443d5e0a0f04db8555c7c5d292f85d88c4be3d6a0cb29097c23142f9d3e2f855782ebc10de169918444e8be100215d11f674c8be3bb61fdb05458762c3af617bb10334e0be1002217712a7857443ba222cf0b1e82ab4759e2f8f0ebd85dec11f60a8b0ac585e2c2e96085b04c5878ac7d9f09811913820b43e820ab09d67c5b243bba0bdd159d48b3e2d920bbd05ee874a410560c2b051582a2c3d16158b059d856ec2ab6163b05098968414061ecd0a918290c2b59254f954787b745f1d294f9b278290c789e15ad15b3830aa6c9f08fd0a91828ec3ba61e8b0f7d8742a789f0a43062189fdc3a161d5b0ec5827ea609f095b061d8ca9c2b592f8f8b6482ef43f7a163d0f1e82ab410e608630509856ec3b760a8b0f45820ac18b61cfb0e9487f344d1f17951d47c5fb417e52a8f8b64875ec16f6177b0fbd823ec15161e8b0ac58762c2f16092b042d856ec3a960b6b0aad8262c2c760a6b0f158284c14060a63047e857e42c860a4313fb82ef43c7a0aad0e948903c3fa217ae9e07ceb3410592c0f8fea857542f49240f84008260418621e510622820b42baa1ec10eb449fde2d920bdd0f66874a417d215ac9efbc7f0c144608fd061d828ec2c760a8b0f458562c3bb615bb0aad85dec79ee0ce30ef18ceda79ef0a130431821cc2c7a0bbd0f6685ef4161a15ac9fbbc20042ba2322704c082d8415612b7785a6856b266ef08010558875a410920b4104f0495de13ba08729cbbc27cc10e529778f768cb1a62ef32170509485de2dc617ae9f3bcb0dc3ec60ce30ef18cedc54ef36b70f6e889de177a1e3d0656828b410b60c5b0b2d82a2c3d161d8b0415875ec2e760afb1753821ca676f0a23047e830ec2c760a8b0ac58216c2ef608730eee87ef42e1a2d369b5bc5b246e6e0c3b0b1d82a2c2b16085b059d853ec2ef608730eee82ef43f7a33670f348d89a6e6f08fd0f018580c4a6e0a8b042d87b745a6f0bbd065687f324a6f16c90415875ec10e61ddd05de878f4195a1d290fe6879a42cb60bf31e1bc762c15f52c378b648e55c74ce2fa70f348254412d2163d10eb821cc10c60a130add876ec15161e8b061d873ec17e61603047e87f0c69ad21d78ebd82dec2ef60a8b0f458562c2b76155b0b1d8284c2b9a30269a6bc218c142615bb0edd82eec15161e8b0ac5821ac3ad60c3b0e7d87cec2bf225a105f98580c5d2e15229cabc5b244d2e0a8b0add8284c14060a6304318ce5c10e6163d05de82f743d9a17ad0aad8756c3d161d8b0615828ec13f61d29047e82354572f0c430e854ce5e16f6177b0fbd87a2c2b161d8b05b5858ec14d608fd0afc8ba5e2c860a450bd749a5e2d92082b0b958326c12b60c3b0ebd8c85c14261dbb0f45854ac18b62d17043987774177a1fbd0b16878f43a5217951d664b45e100216c90b1e85ef4177a1fad058682f7414861d29046a87fa4114217f4990bc280c10c608fd04398290c2c7a1fac9c0bc20043f860a23047e830ec12760a8b0bc585d2c171608b10658875045bcf0a6104c04d79e3ec60ce30ef1823f410e61e030eee858b25dcf082b0ebd874a410e61e3d0eee82ef245cf0801062585d2c10b60cb104f08548466ce0bbd0eee8273410e61dad05bd8ad9e3d16155a99b3c5b243c7a0cad0e94828ac3c56158b0bc5858ec11f608fd04398780c3bba1fcc9d33c5b245f4e163d0f1e874a410561e2b054585e2c2b7608fb1033c284c7f4f086304394be9e177a17cd04e68284c2f5a33a79543856ea474f1d7b0bbd82a2c2b16174b04c58e06c196131a785ca85412434f1d291f53c23543a152ea78b64874a46d8e17951b1387ef2654f0a43047e48a9e2bba1d289e53c20042d920c8b04158766c12b61d7b04c082d347b8e15210ed6876ec175a163d0f1e87a2c3ec636c70439874a439f608fd0bca8f89e17462e278ac982fca6c4f1de305f985f4c2c0615229913c20042d9215d10ee8882ca684f0ce304d6821cc2fba0bbc9813c2eb414260a430501823f26f8f174b056582a2c2f161d7b0fdd8f71e2c261e130fb18338c7ab539c78f64832642ed20ac890e3c5b243f7a16690aa44db1e2d92082b0ebd8f20c3a5132c785888d4ec17221e151fa34d31e149a154d0f7a82f0c2c263c6d0add4fd1e7c8e241d0415828ac3c5616d105458562c2f16172f0add858ec11f62ded1cb582f0c67e53e4793438776c3fb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8732890879a4ed817d918b6487b248b220a130add82a2c10566190a2c8c5b243d9208630439823ec2f161e2b30c8c74a410d21fa90600824c443dd4e91860091c44659209f90f7c833643d420940b548c5b2414c60a130add82a2c10561d7b0e948be3c12a22696ba48d8684d0c217ceb248c5f9c92821dfb044585c5c116548918acb8781c148d50918600821f42f321f990f8785e3c109e1e4f057c858548e231f47374082b1ab62308010b648c1fc2b3a5e1105458322c10561d7b043987774177a2f8f0f1e89a5c3a521e690f289bb04130208fd051087e0c4bbe24deaf08c5b24167615bb05098280c10c608fd043987e0c148608fb211085e2c147a1e3d0f159a1843a5208690f6482abc175e1fa911de887fc2b12344905b3857b46b5d601185568cdba802308010b648338c3ec61de337708776c17b61fdb054587a2c3b160c8b041585cac18761d7b062d873ec199617bb047e821cc6bce1ddd04288c89c14a2520104c0832c43a5233670aea878843fd16ee1ba70823f43c06160338b082a2c2e96085b0add90e043bba0bdd1d67821cc3ba208b111d38214445cd74e1861d828ec2c760a8b0f458562c3e560a9b0aad828ac2ef64cc12cc09d602bec37e610b718338c3ec61de335b0826ba8ec31e351c048255413696b61acb0830ec2c760a8b0ac58216c3bb614fb0bbd821cc3bba0bbd169b87ef44d1e3366acb0ca1b42a9d696184019258670125440b8b0c75ec4a6e08730eee889dafcc34aa13e308776c3fb6322f05458762c10d60c3b0bdd857e450da0a130aa78280c3eaa2e08be30c5b24c342286d0aa79a18413921e3d04188e99cc0820bbcb430c5b24459e163d1d679ce841516082b0435875ac3af61d290afc8be3c10e6179505229bb042c8608fcb9d0c216c2b76438105018218c11fa08730b2182dec3ef61e8b0ec582dac2ab60a6b3110857e4155a0a44b0d0c30ec1476163b054587a2c2b1615bb0f9582a6c2ab60a2b0bbd9aa86a2420a12a550c20042d921ec904d782b3c19be1d1f14368588c477a0c3b051d858ec12760a8b0f458562c2f161ddb045d856ec8d8275c105b582a6c2ab60a2b063585e6c17160a1305de856742bf20b4d0b31828f43c7a4b010e79874a43fa2086904c087ea42a824b412960877ec2b122904a890c200410c608730b1e8b45c177a27f7052197d02ac43087d0b838221c3bf608070bf385a5c112e33b4a910c7d441281622199b796402844316c905de88b3c2f7a5f810f66877a42b5a294f0aad9900410e568218a8c85f54106a241d0415830ac14561e2b054587a2c2b16178b0add853ec3df6163b047d8a1b4159e205f043185e8c3bc60873047e858f4572d75c18eed91b043f7965c1935d917065a76234abce0c300410fa3d410aa68253410061cf5048682502fd831f472f60c77ec19cd6ec185018580ced830a1305f99e6043b7546c1845d856ec14260a0323a052b0615a60802b960c5834100552c1860092d045dde0940be60cb2bc3b4d5cc18aee82ef2d9830c69058e53306918216c8ba60c53cc70121f530459513061802087d04868270c559148c18ee88d09c3a5150c18ae88c89c66ed40c18bd6856b4be8317210bfa5bd063bf61696a7a0cfddc702d77418b49832caae830a230fe1823f28e8309f30b315ed0650da25551c2d5ad063dda33f2a5a0c3004156615fb067385a5c128214f30f068562411a6099caaa0c7d1c158e1dfb050385a5c192e6e40a4a0c2acc2fce08170efd8201c2e2e09973720ce02429e608d3045955906110e64411def8201c13722bf2b520c21f42f0e08473300877ec100e1f47040b827e43df20ad91db05510615a608b2b220c21f42e0e08870efd8201c2fce0cc732808200ac0831ddd134b8c9e4bf030a1311678280c3d9a08fd18138310c2ab61d5b0f458762c16f609fb1f53821ca87033f5f050987f343ec61e03047e5d606177a1ddd04398338c5a2d79818f45873eab303174b042d8776c11620a511d3387d8c3bc63366af40c5fd43b596e818efd8281c2d2e0c971c6459a06100216c90b8c832c411621d4137809fc047b8e1e130b09875ec2ef61f6305458562c11fa1e4b046d87d6c2a061d0305a8825a418d2408184f682c72fe0315bb05458f29ade0316c917d08bab414a215bb1d3382a2c19c62ee6b580c20743ad14b01be8082002e60317bd0b1e878f4d20143018af682a72fa0316e3052282eb42e860ca10bfa55406a2021e86b280c2b6413f14501845087fa2f20336d10b3156406604e1612b480c56ecf0020a8b1b63544063bf61e26b080c968412660c351ee3578063a521e3d0bde53806477a3dd8bb00c7bb414e1560191de8a582cc030c010bc38211c3bf608070fa387fec515d520185d18ae7c3c2542018add9e00415161ddd2600c75ec10e57401920e85ef2a80317a312ff590063d160b7aa200c7b143f8978018add85eec15161d8b041587f6c483a1fbca000c75143bb6322f054587d5410d61d6b0afc8591247ff1eb511de82ccc6bff272f0bc3497fe14461e129cffc58f43a161d430fd6487fe18021ec9043e82acc4cfe1f13044982a4c3ae60b7304fe8f87c483e09410f7c857ec17f61ffb0efd85fec100e17170ba38249c108e0b3311de82cd417620cd1173f87ea262ff1635120e8e1fc2c252e7f8bdc8d9fe3b121e64933fcd6fc2cba339e953fc75b42eda1fb1063885b443a3e23bc923fc2a2c2b95387f993c820aa50ff3ae90bde4c1fe645e207f8bde87ef43c7a3ace9bdfc58d4483a0a130b09828ac1406158b0b1d823f26b7f0c010f6482acc12ba08dd056e823cc3fae1d8f0f8f8317c2c7e3b3f0fa38231c3bf617fb0afd87b1c178e09410fa88336417621f35139fc2fe43e093b3f8600821f413f21ef91bb88336410721eb90f618770c175e09410bf7875142aaa0bfb0bfd8259c2ada15df05b685b8c4fbe16d1066f8ed7c142615bb0545821ac3ad62f1e93efc5a6417613bdf860085c1c110e1dfb0403857ec198e28ae92efc300410fa14fd056c8ae0413f2) (ReplayFast.packedGroup 6 0x2d37050959da63dba0bbd051e858f43c7a79690bb28243cc6d309890f69955a43bf61e870b8b88fbc7171556985b38339c2bda169cbcb4c5b24c0d208730ebd82dec11f60a8b0f4585e2c1896174b0495876ac10b609cb05f5829ec3c560b7905848554c3a5216e105d282944121e08b104c482ab4105a3c0f0b3a826542c1e506906049c1a6490a08c8a834d1ea4180160698b648218ceb5273a90bca874a418561e8b05b593f228f5309411695878343bf61ea70f265cea63c6a1d1b0b8d87a2c3b160c5b0e7d85eec895175a98aea9c6a41516085b0a7d8fd7cd3530bf324d4c5fb43f9971a98eb5875ec915216e317c782912bd5316c90f6e87674177a15230b1e878f41676173b0f9d82a2c3d16158b0415875ec18b61cfb05dd874a410e608630bca912a614260bf30bf68b4dad1531ed32388522a63d961deb0b0d831ec1612206d066a57ca618021e110ff082502ee531f170bfd8589ace5308012824983249792792923a487a64133215990ecc82e6410ae1f3705878223c3b1e1f8f052794f22f25308010b64877543faa602910c697e245f421ee50bb2856ec3b760a8b0f45874ec18f61d7b0a958316c39f65d0904398218c3bba0bbd05f9878f43aa61d293e8482604b05215393044560a62b2617ed047e8b4dc2bea1f42b014c20042b321d993464875ac9f933a1106075df263d0e0b870efd8781c2d2e0a971c0485cca9793082b202497322a79316c90bbc82fdc899208630eee8784c177a15bb0edd878f415161e8b0415854ac13d61cfb0e9485e5417e631d10ffb823142c2a66c8ab64c2ab4145966c98b649ac0415460c690b8887f14d482160f11de82364534209f8ae64c20ac3c560a8b0bc5856ec11f65e08a264d742410e61d7b3464c2a2c2b7616132864c5b8c181d60c98ed585eac1516158b0ebd82eec2c261e1306718fe9a8e9308010b6488634bf122fa10add876ec17760a8b0f458562c1056172b04ad85bec2a5616ab0e7d85eaca89208fd0fb1949243a520bdd05de858f48a1208630bca82fccfa1209810a9c85de4d6021d9304a887d62a4931e3d05de877748a1208d536848742c16863958aa24c5b242f46584922f8874a2b0930bdd05de858f484124508a824c30ec9212404985458218c4fe15f89840085b24ba1245090431877743c260bbd0add876ec177617bb0f1e82a2c3d16158b0ec587e2c1056161b061d874ec18f6152b062d873ec2c961feb0b8d874a42f2a0bf33e8482604911260890fb1857d4e51215d30fa185ce43e720cd4b944de2243e721f430f5288eec3b3a17ed358087f3414a20aad0ef082a82f1131d53066a85ce43e8548898f1a87f4c811260898ac9823f281131f630afa85fb42c5a1fcd052882ab4a6121f430ea987d94154a0aa10ece87782a6131f3911dd8764c2bc97d098f289ac02ba13163d3cf85b426100217d1228087eb2aa1317bd0b1e881fa8a13490904398be8464f21d7aa484c30ec2c760a8b0ac5856ec2ef65e098b099b82619c60872a704c200429f2177904909182611c20980bd04c200429f208f90a9c824e4130215590637508262d921ddd05de878f43a5217951713550265a7614f8b204c5b2417863df721f88a1b410460c3b0b1d82a2c2b16085b0a7d85decc3420ce30ef1881fc10e61ddd05de8fd7c5a6e33670516879a4751d43f1bc788338c3ec61de3153b537c618021ec905b885dc4119145f18f1e9e7c63dba0bbcacf8c7a542a0969f1843e87d1c8e221dfb05698dcba83e3087d0afd8581c65921dfb0f0387d1c182e1ef93d78c570c10055af1843e85e1c108e0a470efd8201c3c0e1717040b8565cd2c14cf1847e8548c18760a8b059d513c62e7a1fa8bc78c5b243dba0bbd0fde828f42c7a1e3d0ace9aa44c34260113468823f43f0616432b9893cc42b9e1657055b8333c179e17f704a78273c3e9e0cc53ad8874a410d20b11060087b24a3625a71049887a842d42154f0fd487914ee621f8704aa82d3c2ff617e50f698249c2ac95a718f64821f4ef6208033638877ec2f0e0b470f139cec2d8e31e870f5385c5c3c2a0c011f778250415ea1e4d0aa6856c4199222db044e8291c11661e070acb8e022ef631ec90ff38205c2ff608070ba38249c108e73b18fd4828641032154f0edc9dcc4169e17e5130e5d6c610560c2b0f1582a2c3d16178b0add8556c11f63176a8d8d52c43c2a0c01043e97d847dde178704238291c12821dfb04038781c3ea217070ee385c5c102e159705d88200c70121f350eec8f7baa963087d0f0687854bec2178704238291c3bf608070f0387a9c2e2e08170acb8aa129e630ac52a985dcc62aaa1e44ab98c75ac16d6176b0fb5823ac15161e8b0ac58762c2f1615bb061582dec2d360cab05ad9aa82aa6316150b888f9dcd262686104375a4c63d920ab32ee883374186e1cf70bc78597c3d520b2f352095904b62242312a1882b4c2c1a0c9d059885b9c100e0b06a118c30043d421e0d0b5087be4fd820a9caa18c300410fa3771126f827e4570208c7056385b1c128217fb05038781c3ea20af505e38761c192e0ba70f26855342b620cc9044e822cc3e6608b50ac187a12bba30c01043e82accd5a21799042c8203c3e1e509104fc8234c3e8e08c70563877ec2ff60a070b4b82f1c192e14f31c0487954196617f304425ab463d920ab339a887c54152a0ad7053b8247c145e6a412b2096c443da260d10fc1823f4d1a30a030b018284c64f25790b068c3004f6a21ea10f0685a843df21f470efd82d9c19ce4300bda8c30046ee26e5115c094882e6a30c01043e9d244fca21fb5043a829d43f0215fd0f2687a9c174e1dfb0f0382d1c19ce16c7064e87be43da617b8bf28dd944d0c21556b728c27e45f961f04bb28d9944d0c209b6b328da904ac826a512d8856946100e0cc6b528c300415661ed127489f6442b020cd904fc87d1c158e1dfb050385a5c192e3809065985a4caf220a8b0add8284c140608fd0fc18937c3f2677918469853caaf2316c9041585cac1936095b0ebd89a5c3a52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69793512c302412814a2585de87ef4147a159d04198fbbc5e666369040f85d942a461f3b0ac582eecb04b0a133412c5b8c3f5d4825840085b244fde52450ace99d14d9f24dc5139097ba42ce21e7104b8855c43ae20b970b9b821dc3cee08f7057b827dc7dde2f332ce2537163bb61fdb05458762c187617bb3c7c56716177a0a3d0b1e90b142cea17ed28349eb1414261f632678833942eca15b72c0282edaf58b15bb0edd82a2c3d161d7b0e7d82fcc10e542c58b1687f34aed22d371faf82ab43b760bbb05458875c3d16158b0ef5830ec10e60cdb0ff58a1b411fa0b1d06218590c3b265cb8b3a2c20042d9216230f018580cd28a1e710eb8878a4163a08db066d82b6c15161e8b0ac5875ec17b61dbb052d97da2d28b7e450fe68316c3d160bdb139090fc2fc8b1d4d1faf9902415160bdb0fed875ec3d161d8b0e7d85eec948b0bf33922db824142552458b6487ef43bb60bdb0fed82a2c3d161d8b061d875ec19b61cfb0bdd8a1b414260ce30fb1933c43c06160329008787416ba0872bbc2c20042d920915058a85c543eae0cd70fdb831dc2e1e0a1f0b0f87c7c193e169f0f4f82f241852510504c0828843cba5a850f2d9b3e42f160c030b118780c1206156b0ba7854143e220c2f0462907c4d1f15a85ba42858b43f9a3f5f0545830ec50da25a10ba787c447dde6e04ba42c780ce60a16cd13f79c2142af247f90f8885d3ae10b68052678823f43af20c3b05458792c2e96166b0eed856ec2a0a0bbd050985544135a0cb0b982c28b47ebe0a8b061d8a1b411fa174f0fc187d8c3e220a130edd87a2c3cd60b0506178ddc4dbd15105864582e2c1516178b042d94812dc0b080135fc8780c2d9a6cf921028260419160b8b054585e2ca40b15bb049d90e02840b0c010510825048ff268052678833942eca0a6f05779601618126978b402c7d8c2bea0a130add876ec15161e8b04ad8252c3cd60bad0a82857442aa147f9852c855e4dbd2174eb5fcc2004d1f26cf90fe68fd7c15160c8b0ef5830ec1302286d047e85d3c3ec60c430b218284c3b7617bb0fdd87a2c3b16178b04a5879ac3fb60acb05de82ab4b5f20a5936f456be6100215053bbc855448e220cb10f69878843f4a0aeeb67cc216c18b60a8b0f45830ec3b7678f9847e87d8c142568f986018588c120669f10ba79dde418b61e8b0edd93de644a20a12bbbcc200418021fcd1faf82a2c1916082b0eb5826041442094132bc82f6c3d161e6b0a8288804118a3d1cb2bcc2ef45a6e0aad0b22832bad2f309893834525e6100216c90f09856ec3b760bbb0bdd87eec15161e8b0ac58762c2f160c8b0415826ac10d61d6b0ef58586c12b6175b061d874ec18f61d7b04a585b2c2a5616ab0f35827ac18b60cdb0a9d821ec39f6164b0bd587fac2e361fdb056589c84177a1fbd051e858f43c7a159d2c0c90564d9b261d9391c875943baa1fd5365c82c542e2a1fb70b4f82f24130208fd04f682e7416ea15530b1687f34155a7ab9058e8320c178a17f0bd5cc20043e060b930a8285544196209211c2d87884b9731fa50af25b2e6b172162d05ba87fb411fa1d693c5cc7bdc664158b9840085b248e726f390f38875c43dee0b1d3044821cade7316c93394874a42a260b13366051ce610020c0105ba87fb411fa09130a9b87bdc2bee164f04cf82d7c2c7e093f04c08e27414421f2f066282c442d3238b11f608fbbc12824639040f82d942eca08ef0ee785764dbd1463984c48e2e43da61e870efd955a2e4735cd92f6c82e44b87142398b108548417595c39840085b24907208732f74823f43ce21d7105ba8564c163948398400830042d9209130a8982c4c2e2615370f7b857dc2c9e099f05af858fc127e332104c0879a412a20c690f0a82884184a1f2f058e823bc1622169906628a3442cea3ec11f77825042bb22298b0ecc20043b6a17b50fe657b6610020a2d0b1685ed4155a0cad05ba87fb411fa1ef71990875a42baa1d950afc859143f5d5cd9ac6c85b22d9b308010b64878042a021541206c92364b1b315150e8a878d291b316c90e94879442eea162ca06cc20042d921d650fea9ed643a521e510eb487b042c597b5984008245419ae0c770b878587c3e3e169f0f4f823f43eea162d06608214419061693058885a645e9a0ad30e918b4ac4e5e1f32a0acc20042d92097d0abe87e0c18fa1f6323cc828043c02672904f6854543a2a171504d9878d4ef3208ad055685914e0b21f43342c822e43dca0ce53fcc5a166100208e5202c5c16610020bd30ea99016616ca7f998bba85e4cdf33162d046082c72ef3308010fe682b0414594799840085b24fb3245090e8a85c543f6e09811338832bafb3308010b64826cc39e667290f38855c43ae21737043b879dc11ee0af704fb82c042b926d19041c85d0cb1321fd505f987f4c2fda1d930b1687f34155a6299043c85d62c53374990b1c859e43bf20cb10a8285542e93309e10af2832c4167223ed0aa85626610fa0ab3348c856dc102a6319238c832dc3e220aa324a08200c3db255410b7c51c66f3d214f90f1a85b843de655e932f482c72c63317590fac9e7a4ba330b950f1a5b466cc327119348c85d643eb208f90b7085944abd169198ec985654184971198fea82fcc3fa617c50bac85fb42eca1fcd0ea9822b43e856619bc0c877543faa0bf30fe985fb42c5a1fcd045682ab43e861e450ea9877e42eca150504f0832c42aa178198bbc94062b03308010b64832442d220a2ca80cc20042d92087d0b38879c4172e1737043b879dc11ee0af704fb832dcd3d216150f8882a8c928215b7040187b64dbd30ac50b4c88424695955e9ab64822c2cbd316cd0f9882eb2f3d309390b1c83352d3d315950fe2527a6142657690b718216c19720a8b04d557ba6100255090ace99ca4178664090f4c826642b321d9905cc8215c3e6e0b0f04478763c3f1e0a4f048085c043cfa1d7d11dd82e743c2a50e8b474c7744196148e99c049bd043d0d50e99f7797aa412462f3333b457da6177a163d04398218caed3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0bed85ef43f7a1e3d05ee874a2cd1b1edd328651a36146e0af7064f8797c127e608cb946c7f5c11ee0c5f2f7450a36142633a70ad6572364bd61ec8b646c30ec2c760a8b0ac5856ec2ef67244bc46c59c412ee5ee8b446c2acc152e15973a605423610a20ab0b046d8c34bdd1408d97998581c619a3eeeb786c7a1c170e49410efd8781c10061697054b92582d61b1e590aac87e52e61b0b652986c7a543c69630d8eed87f6c15161d8b0ebd85eece489750d84d282edaaa1b1f950f1a59436f5ea490d05be85df43c6e6a0ca486db834c3b20c5b0f45876ec142616e30b575b836ec1a179720fa5d836100216c9350683244b03265f5367c5a836a01a7c0d0f09950049fea1fc315385f0362f761d8b0fed9d7d2981b3941043e5d036156617e7040b877ec100e171704cb8e024abea14f2a806c2ecc2f661ef72c1287674f0016ff58afd825029feb085b0eed95da42e1a1fbca3fac5b242b7617bb05458762c10561fdb193658fd63c720a39066a5f7d63b3a1e750fde8c7bc2c5975f58ece87ef2abeb08d30b99597d6a80209750edd8feb42c5969f5a8fa93714bdd171f5b1d2828b2a3eb0a23175697ba283eb0b370e878563c189e4ef5af7487f6c3b1617bb28648284af5eb0801353a87a04133215990bcb82cdc3a1e0b0f0ac78763c3f1e0c4f0527824042e021e7d0ebe97ba43bb60bdb0bed87f6c15161e8b0ac58762c2eb61d7b0b658336c39f6164b0bd587cec2f761e13050982f0c19c608730f0a925d42a461e9305ce82fcc2f2a15950bf89a5d613da151ca4bac7974f4ea1fd50bb282fcc121e169333da85a64162238b8ab3ac5b24139268e90aa85e9d616f217310b705a9d692f20bc329b287854e9aa0b7d04898544c3a26171305d985ecc3c6e15370f7b857dc2c9e099f05af858fc127e0a7d04be957543cba73b51f778bccaaf6b1d550f1a59ed63d0e0b870efd8781c2d2e0a9718845ced6100216c9245a8216c18b60a5b0b2d8796c15161e8b0ac58762c2f160c8b0415821ac3bd60bab05ed876ec3d5615eb056d82cac2ad60bbd0509828f43c7a6ea50b71874a42a821df931b49b35413024ad5040f878e42b4a0ba50aea878843ad20b790ef887d62916b4e253d9a5c2d63d9216e90b4c95cd4103e69791c5c87fc4534a1e86ab9ac78e4b9a967358b2c967c28e6b385b06585ecd6100216c905de87ef4147a1e3d375285504c6d2081f251a9a094142615bb0edd82eec15161e8b0ac58322c10561deb0b55827ac2f5609810e94878e42b4a0ba50aea8788416f21f590ef883092946b080131ea8cc8410560c2b051582a2c3d16158b0f75856ec7ebe0beb04c58284caed20a2d04c085b8c2cea1fed05c8878e42b4a0ba50b4c857542c122d6d06128332414b208ef04c3830245e4163d58eca82544145a162d065687fb4713a0a12aaeadcb542a460b3b0b9d87cec3cba0a8b0f458562c1916082b04f58316c19b617db05dd82ef414261e3d06569de64145a4ad585c8920e2e5ab21ab0bed8562c3cf67cd585ce858cab9ab1d550ad25b3563b2a095105825d356e6aa17c30f118308cd1aa4dc510d55a35610021db50b6b859dc143e085f30ec8216c18b60a8b0f4582f6c3b760bbd0fde8284c2c7a17d338b05cd5610020c0129f289c84177a1fbd051e858f43c7a159d224a8588c10467d950ada85b5c13ae167704bb8323c143e1e1f062f8797c3abe15010f809876410b6165b1f7782a2c3b162f330ebd8d00416560afb043985e5417e61693040e8764c3ad21e6f04a8858bc10aa169927ca8b4ac12825f958efd87a2452094f95860485764114a0ac923cacb8ac2c4d7b958f5385c5c2b2e1e4d1c04822741165639584038221a872b423904005f656100216c914369b3e45eaa0c3b051d858ecb0320a8b0f458562c2a3615bb0a7d829ec2ef65cd92bb48554cc81208730bf6859c412e2157105cb85cdc10ee1e77047b82bdc13ee0bf31f77857545e661da531b482eda892b7715358a973643a36171b0f458762c18b617bb050995da43ec61e0326785dc562cfa157d30ec8548c18b61e8b0b9d5ac56862a63152f7487c4414ad63158f88832da862b08010b64908542ce21e7104b8855c43ae20a290f3b823dc13ee636905db9d8543ec60c430b218284c174a4e159ca8856eaec2b4cf10f018580cce8a0b1d0aea8236c15161deb063d8554c3b494215840097ba43b2e1ed70feb824dc3a025819042d8316c2cb66cf9054587a2c3b160c7d0f0198da43d961deb063d875ec3b760afb0aa982d5c1612087324f48b03ca40153e58eed82f6c2fb61fdb041d82a2c3d16158b0ec585e2c3d96082b0b95826ac19d61deb063d875ec12960c5b0e7d8592c199617bb0f8d96064c3b20a132e6c937142dc60ce30fb18588c3c061fcd0b16875342d5a0cad0439948042baa17950aca82e54beca08010aa89004419620b0104f057d96100216c905008780419721d290b6292d943fd15b6585d38781c2d8d4b658aa9856942e1153658400875943baa1fd53952828042c021e010a8085504874a52650fba8588c2c0669450ba78245419ae0c770b878587c3e3e0c9f0f4f87c443cba0c011f7782504158a16991908549962d924dc5367c89c84177a1fbd32049de64147a1e3d0ace82454162a0cd7063b85c3c2c3e1f1f064f87a7c7ebe3eef05458bccc3d961deb061d82c2411fa0c430b2187e94c6d20aeeb1d2cfeb43b7543a584008244c2a260b130a9b857dc2c9e099f05af858fc127e1e5d0bba9ba94177a0bdb0f458316c19b66f98b752c3004147a3eef16958bccc12821dfb0f4487a1c954b169906645ca96ef0a47250ada8275c12ee0c8f0f0f8317c3cbe1d5f0b3e855f4c3b20c5b0f4582f6c2e760bbd0fde828f42b3a08330a918fbbc2eca2f3331b487bba8e4b16c92292824a43c6e5819042d8316c2cb66cf9054587a2c3b1616030ebd876ec15f64a44a292d2094122615370afb8593c133e0b5f0b1f824fc14fa097d2512938963fb61d8b0bdd96092cc4b081f2312c30047dde) (ReplayFast.packedGroup 6 0x9890f69955a43bf65fbd8f439bef616220cc8a7dec56943b4a1e39058459ef6118a08d90f8882a8c13f26ea534f88314c9f2963bda62687ea2877b1d1b0b8d976f63d161d8b065d85eec2cc61e12b2ded4af43fb545bd8bce85ef2f37b1dfb0f63566f63d361ddb0646877343f7951bd8f9082602c37b080105558216c3bb615bb335e53af610560a8b0add922f2cd7b0bbd0b0987d64195a09c1041652af63c6a171b295ec762c2f7648bca15ec589c5c561f48ae5ec200414021775058e853c4161269790ed28207ab17b1d0d3e6a8548a917b68250b095c2f6455a0800a85ed41b4123215190e8c82c642e3217d5041a828d4c27a1e130add82a2c1056533d0f1b9e2e2a67b0801369e8220419020a37256e5b4f6ca7a0b370e878563c4839653d84009c4f42cee0a1f0a8087c046801713da36e8327c95b9613d8b64988f4122a0b150b8a87d5c19ae0c770e8785c3c143e161f0f8f8327c2d3e1e9f332e588f6100263dd04cc876642f2e0b370ac78313c1202241d0415878ac1516178b0f25859ac10b61ddb0add853ec11f6150505098554419c608731d6782fcc145a162d065685fb42b7963dd8400947742dae1677042f8557c2a021f011a0082a2c10b615bb30ec8284c19c63acea8eedfb74146e1e37256e5fb768dba1ef71990820ac151615bb2c1259b76690a081ea36ed2b7415ee1fdf35765ab761516082aa56edf374126e09f70f4f828fcd5d97cdd8b649d174122a0b150b8a87d5c19ae0c770b878587c3e3e665d0f09856ec3b760bbb054587a2c2b160c3b04a5879ac18b617ab0f0a8743416220a5d31ae8748c5e99635da72e820043a1a2f4d28ae87e0c2e9e08fd18fc87b7416ea162d0aa883304e2bb1d410a7c54576158a35e11ad88f144695a154113d85397618020a1105f0887baccbb0bc30f0a9c97418760a8b0add93de2e4bb286d2ba085d3c3a220ac5108487be4107237c8ba2ec5b24efda159d04de87af4f33a175d0beb87ddcff3a0a130b71876baff3b15bb0edd82a2c3d16086b04ad830ec12961e6b062d9de64145a1fcd1a0085544cb3a1df90a828220c11fa1f630afa90a32cb3b16e30fe885eb2f33b08010b649c4743c2622792824983242b761dbb05dd82a2c3d16158b0ebd85bec12960c5b0e7d8592cb0326aed0b38825c42ae20b970b9b821dc3cee08f70f0082c043c2a531d04398338c3a161d9d0b7082c448e3a0cb7056282a8c42121ef9041c89124ea19471d8a7c823e4168608fd04ac8220cdf99531d8e7982fcc2d266d1d2e8edd0347d816d1d860099ed43b2615b705888fbbcf23b0ac9066483024923b1e8904a05c476100216c905e19ffb4d5da167104b8855c4172e1737043b879dc11ee621d0b5987854a439721d8545853eaa43b0b112cb658876d91a286d065b878543a220ac5108487be41072244905db826943bd60beb054587a2c2b760b7b39225ffb6100216c9054885a44f3d977eda5f696fb4d5da08d70feb9f7b2b7db0877047b9f7b297db16c90aae875742eba7b2d0ade5f7b6100216c93d7682a442d225eed0f0987b74f3db5819042d8596cd9f20a8b0ec58580c9e9a0afb05f957bb62b761dbb054587a2c9e9a0c5b0eee96062f5db6aed0f0a913b2d5db16c90e94820ac14561e2b25e482a2c2b16178b0add853ec2c7608fb102f513b6100216c90b38879c412e2157105cb85cdc3cee0b110f2e87b74ccda0bc322b698c34d91a15bd1436828f42c7a0cb7043982b1416f663691ad887a2c176e1ef905f5820e41349456d8b59965b2f2db0cdb0a8e565b692da348505db525b6c2da0a130b7187adac2db15bb3d6282a2c2c061deb061d823f418861da4b336c30043c262ead0edd856f43d16163d04f591424f58a1cf30b499d0347d823eef33da82b24199269190f449a8942b6d486d850882f841281506d840085b24cd1a614d2cd682a042d021e7104b8858a43c5275ad0fea85e743dba1fbd05ed93714c61a2ead0f458580c39f60bf2bad6c7b742f3a65ad8f24916b63f7a79ad995682f2ab35b08010b64982b43b920bc90be482f74e55a1e81277a5bab62c9215490fb287c22ad5b0ab30b4b9de44aad17aad8eb2830542c1e0af10fe25cab6be5a5ee93e5682f0c5d597cadaf749a7d49b8a630d17568780c2c0616230bca9a512b15b1fa92448853ca915b0c010b0885f84128160adb7968287c10be5f2daaa69d632de5b16c93196855742eba158f13909ecb65d5a0bdb26e287a2c3c060c5b0fe658cb6100216c92ae6826642b321d990bcb8743c12021e7d0ebe97ba43bb60bdb0bed87f6c1076630d054587a2c2b161d8b0bc585acc3bba082b0b9585d6c12961e6b062d8336c39f60bcb0bd587cec199617bb0f8d8c8bc3a5231a70f09878f49f9a09d30a919ff34acea7df4a016c7d94e6997fcd857082234df9b15510b1653f362dca0b790670855442c5a0a2d0b5685e74fb9a15d50f7987fa42f126974bee6c5b2417e61e350b0e827a43c9155cdb8e6832bc2dc60a130bdd8762c3fb6758cb8e6c20042d9260cd34fa97ba43bb60bdb0bed937145d5a630d054587a2c2b161e030b0182f0c2c4616b30eee8322c1056094b062d82f2cd28a322f0e94858b43faa0b952008855443a82342ab066c20042d920c910b489ed34eb194f4d84ad875ec10e60ce30b1e85eb2f69b4dc53186831f43bba3d1eb9a6c20042d92159905cc8743c2b1e1d290eaa824241349554d85ed98c343d161ddd062d98762d29b5cd914368c8a2e29b234b139097ba2c29b0b7d0bbe8544c3a260b1305d985ecc3c6e1ef7053e825f4f31a5c4d0fce87b74eb1a1e7505ed921343c395c4db7c682f74c8994c4d8f6982b543b121564b226c5e742de22e330a8e9a13617b6484d8f458336ae09b16e3061c8555414264e150ad257e36bd821ea6b7c6dd6343bb617db0fed82a2c2b161d8b0645820ac17961f3b0bdd8cc843c2615230b728b4ec68554d8d8bc387ea2eb1b1edd13a95563618021511060882502f31b16c9042e827942c66167b0f3d82a2c2b16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b53943987ea2d6a76c530f1e98d4ae6a709890f698d352c6a71d0d3aa99b54c3aaa66dcb6a9c78d44cda5652baa9c5754aca60a8b0ed587bb467e616b5066282b146a161f2f0fd78773c103e704d061c8781416f15653840085b243bd60c9b0ecd8256c169a3485040f856943b4a1f210f7497a02d8a7519339c99fe4c3dda33f30b5a8d42c8b45585386298200ad0a70c010f6482a243d121fa9373182502ff2708010f1a8546c3e360a8b0bc587b2c3bd6083b05de828f4c6d27092b9c9c57543dda33f30562833143b9e1f2f0eca87a54664208ef06159fc4c3d16081f04e582fac9f7951938aee8cc8410560c2b054587a2c3dd6151b045d856ec13960beb3b8987cbc89261e350fd785554103e69793f89853c4e3454c93840082ac4196215d119195124e100215d50f4a823bcfe267093840f876942b4a1f2105845fc4e10fa1ed31c5c94b8cef9177138bfc8598cb049671386669468c3e5a50bd053187cbc3dba6312a989c27143cc963138b649a04c13921e3d05de8776c17b617db041d82a2c3d16158b0bc58322c2e56095b04f58306c3e761e7b0f8d9584c178665bcab09d184cb5864482a309c5b243bc66c130f1a875543bd2081f0bd682b349ffa14f134bc5b04e100215d50fca9b424b17a09810aac82fc414496813840096d8c89060bc3217185a54cbc61ddb05ed85f6c15161e8b0ac58322c3d96082b0ef58336c3e761e7b2e5e8cc84b17a098104ca8288411de4fbd33125978e177a1fbd051e876748c726ea5040f96b8c11de09951990820ac18560a8b0f4582cec13960beb27de8548ab5c7087d060493e54159252e386298214cde1942e38400878d42a361d1b058d87c6c15161e8b0ac585e2c19161ecb0415877ac2a5616ab04f58336c2f561f3b041d8cc843f7a5cbd0ece96e8c13015b6384aa857543d920ab3065e83314db460bc3363182ef4147a6ea53d3182a24dcc61fa90b2a87fc41592710304c399ed43fe617fb0af3820f2dcc71787052396bc43bf61e07057a9ee52f4c70cc90f438561c3bf608070b4b95ab4114e38090f2a826d2d8c708010eed82f6c2fb60a8b0f458562c1916082b0a9585aac13d60cdb0bd58266c3e76332131be82604b7461d9d0f3a827d415195ba3a56a8548c3ad214f10ef89a5e43eb2081f0f1c82de2db4759a332de82ef4147a636922d1c207c2aaa1faeacd1cfb042fce5f951c585c68e184a08eea8d1c2f7ccc460bc30f6e9a28c85464dc319909f90c3e5e0a6304a887ebc2aaa081f17d682ef4147a6368a151d328c9b8633210eca9d08a99471e350a8d87c6c1516178b0b6d820ecb38568a38b649dc8cb5861e350a8d87c6c1516178b0ef5820ecfa4577238aea9d88c3b9e16c93f2187cbc14c61faf2a9187a2c17d60bdb3e91c2ef4147a15e90ed298da4103d5523840085a2c17360c5b0ba69de64145a098106028581414720bd105bc8211464a21daabb11c2b14cf055623b4468200acc4753c30f6e9908cd8464223041d97f0c2f161f1b0f1a5088e2d920bbd0bf49308ad84715d52611dcb0ce8477e430f975508e14720980b211d350cbf860bbd0a9e85b6c2bb60a8b0ec5876ac2b7609bb35e157f0e3bb617db0fed82a2c2b161d8b055d85eac2f766bc3847c8584c2f0a1ee2a9e1c773ccd861edd34e187cbc118a6782a6e1c20ac18560a8b0f458776c3db659c38a9e82ef2d3870a6319a0856ec3b760a8b0f45820ac3b360c5b199085d3412a20a2cb361df90c3e5e72c32d61c5d543f5d6ac38eed92b0e15160c8ab961c298c668215bb0edd82eec2f760a8b0f458562c3b160c8b0ef58766c18b617ab0b8d87f6c2e9a1e350f4a823bc3dba08010b64828b4177a77990b02857a4130214f90ed2828843b9e081f0562874448c4a38b126065350ec2861f2f19a0856ec2f760a8b0ec5820ac2e3633210eca878d2c28717f923215050e12c24608bf21c33142dda33f31f608748c71621531177a5190e2d926f830f6e82ef43bb60bdb0bed820ec15161e8b0ac585e2c10561d9b0b558316c2f561f1b199085d343c6a1e6904ca820b4b70614f906629de0adf070cc523c19de0e3b9e1d1133c1c5bb47f954783a64192e0af7070a0d04a056e0e100209c10fac52e0e100216c90555876ac1036151b042d856ec29f208f90f1a8584cbd06332105ee879a4132a1f5904e0820b42e9a548305cd57a0e10020c2b0515858ac3d16158b0ec585aec13161f9b0f7185d341472098104e083304d61a0bdd04165320e151616db0a9e5520e3d161edb0a9e5120e3e5a50bd053187cbc2cba46030ee78231496065c8d358195c0ade07174b0add96c0c19615703b30187a2c18566c03255e56c0e135a1612b581c78f492054b0384238201c3ff608172f9493034d4815d0384008776c3fb60a8b0ec585cac19961fe90458878845c754903b2de9e7c2e2071ec9056487a1c130e1dfb0bfd85e1c2c8e1fa9066882ba2cc071dbb245e5180ee8060c8b04c582a2c2b16151b0eed828ac3c6a169922f89b00e66420bdd3ebe5d00e2d9252fd04e4878f42d3273fd0ee287b74177a0bdb041d87a2c2f160c1b0f8d954329ffb1edd05de9a134163967fd85d585eac3d16158b060d82c6caa1973fd8477977f42f56158b0bed9e7c2bbfb080124fe826042ab214f905a08289413d61e8b05ed9e7c293fb0a210be882004180272fd047c87e843c421fe906628a34411563ec10ac58fbbc2fd670b504a05cbf614721faea97ed0bf49d7a3320a17ec2f74d9fa16993ebe5b3f62d921e350e8d82c6c2e361f1b0f458562c3b16178b0a9585aac13d60c5b066d85eac2f76083b0b0987ef4177a0cad39be823bc184a0c691e075cdf63b8a747d31bec57c42eea0b1cbebec20042d92169504ca879a411de527d05458312c2e961dab042d8776c2b7661bd0fde82ef42c26159d0656826b4105a08b133de8773c29f270bd0f8687d042dc1527d8f65877ac88fa65bd05de571f6100208f90ba085de2e8fb080104c087d64e179447d851e85974cf7a1dcf27de8207ca0fb) (ReplayFast.packedGroup 6 0x596b0f9685bb42e9a536b0b3a9a3ac14e21f070bfd82f1c2c2e1f05198e879542ac568eb8b6487b2417220cd10616820b43b46086305ee8c8743a5216e9046a87ea43c6a17870b4a877ec3b8e0884a9b5c7b242a9a22210f538569c19a21dfb040385e1c110e456b8fd49e5ae3a620c70acb5d7ba4131d696b840085b24f682473505589423414a23dacaf35c21f42ffa16f7064f8797c3fbe5c6aa335c74a43be617e90f1a5a9ae13860802a535c7b5429e5726b84398598c3af60a8b045d5f1ae19da0a4cae35c21f4156616a30f518268c2b461cfd0f7e829cc52ed686b8add82eec1516158b064585eac133640aaafd5c76ac2b764fab847c8550c2c2557ab920e8c5fc105615433be556eae2d6609b337558784c2b761dbb05dd82a2c3d16158b0645820ac2c36175b061d875ec2d96152b066d85eac483a14f9047c946cc2baa780ab755c2e8c2be609f3047e830ec1476163b049d82a2c3d16158b0bc5824ac3b56151b0f0d828ac171614f9047c890748957580b0f1a5e2ae877a5f2b0b31973642ec608bb3055dcccc10e540aba70499cac11f15f2b847e921cc18761e130545900aace57080105ac8220c5dda0980b595c2f6cbb7a1fdab995c7ef4f0020bdb0f099f4ae3d160cbb0b315b4ae7d82081731e98201c108e5c8ca295c5b2413e61df30f0985eecd2021d8b0b8d87f6ce8661e34af15d85cc2d916e2b8b6293ef29c57414304005d8ae2d9208731d2d8782c2a16156916048584a94571d7b0b6487ef42f7a682b0439990ac6d8d6c2b845d856ec2cf679010f09590ae2fd216f3255989ab41265682b8f058582c2c26236d0f19580ae7d82094ca015c22ec2cc57fcb857685b4410e16fcb867285d9418dd77cb8545876ac11f167cb86768cb1a8f970b0305d1853e4a1660a8b0ed55cf2e100209f33ae582664189e14f904399cccc3b5575cba265823e43b5617ab0fd582a2c2b161d8b0415875ec2fb6097b04398244c2a261d13058985c4c2a6e15f70b278267c16be163f049f829f412fa0a332a65857742d9233210bf4916f2a9971e150b2e9d7ca899708010b648550c2f0a794b0a7c876ac17560a8b0f45820ac1356086b0ecd8256c15761d7b0f35832ec3dc60873053e9d52c66421d550bf4877a415720ca139c55d52e2d920bdd04b49c8cc2cc5794b8b6482c0c643a09130a898744c162617130a9b857dc2c9e099f05af858fc127e798b28259b12c454e08010415828ac1516158b045d8262c90956c4b840087554157209ab0ad582a2c3d1608bb0b459212e13021e591d385412e100216c90f1c832841642081f05f29362c2fd2638b05458766c12b60abb0f719ce2e3b5a1ecd05a658e2e3bb6167b0bde828cc2b3a75f2a6c5c5b24c7ea1e1b0f45830ac454d798b840085b24ae16648b0e9482f742cd2428b0b31879648d161f2131fa8292448fe161aa345c200413020c8b0b4582a2c3d1615cb04e596bca851708bb065d82a2c3d161ecb0b0d8772ccc15648b8400820ac18560a2b054587a2c2b1615cb04e58786c131663f504c085b04b5e5770b8ac5858eaae1716c90bf4827a42f3a5b0b84a49e6b42f794b0b8400856ec3b760bbb0bdd82a2c3d16158b0ec58322c105609ab0b0d8766c12b60c3b0ebd854ac2f561e7b0fed853e411f2272104cc92bcce3e66a0ab305c5b243a5263f50b3496bcad41716c905c4997cc2b3a6ff33c0587f2410e679e93779921cae8171dfb0bfd85a5c3e4e3c08bc05c95dcb01708010b6482ef42fd21d2931fa826042d820cc10eb45bfce122615130e8982c4c2e2615370f7b857dc2c9e099f05af858fc127e0a7d04be87acc14661e153af9c5a6416224032b2f9c5b242f7a1fbd0bf4895dc3dee53d2b8f9c5b243c6e082904399e7a411fa6ef3858187c0ca2e576f38f7682c4415920a7131ca8561ab5e70a490b5287c2295e7150b0485823543eaa0b5505de85ef42b3a64f2a679c31c4129a38cd11de593ce100216c9387982ae43a020b0111535c3ce2e860b1104ab92dca81e70c011e60831c42e0e08870efd8201c2f0e15873db9c33244e0a6b738b448250296e771730b3885cdc10ee1e77047b82bdc13ee0bb705f2826243dba0b4d0ad682ddc3da6543325525c5ce454e16c8a8b9c2774f58961738bf4854f282e708010b6482664469608fd05de830ec1476163b049d82f7415161e8b0ac585e2c3b56081b0a8d87cac14560b8b047c878d43a526b0d04c082c843e421fe8a439c20042b760bbb05458562c187617ab047e8266429f177b38b6485e8c3c2615bb0edd82eec2f760a8b0f458562c3b161d9b060d8316c2f56171b0ba6853e43c6a08830eac830b43cd21f94a4d9c78e43a1217a4a8d9c23f417460b590441875643e061e130bdd8762c2e361e350ef985e542fe24080a559c2c6c17761e350af98784a856747333a598743c2b1e1e7d35995d2ce469627213399942cc15161dab0add853e416061e12a859c30ec3af608732e6c9a53416360b030ac595cce2f5614f8b399ca9c4afa54733850f8217c2cfa6b33843995f4ce6670a8b0ebd54cce469627212719823f42f461e1334a6856ec3b760bbb054587a2c2b161d9b0ebd8316c2f56174d0439853e43bba08830fe6538ce1876163b05458562c2a3615bb0bbd973647f4e1e12b919c53e4120a17ab0efc8562c170a0bbb0b09530ce15860802ba19c5fa42f795433843e87a1cdda677c90efd85a0c16ce0ce70bf393f4c10054033b38985b7cc3a66fd3b1e98fb029fa7150d3be9c57b43d3957d38ed58546c117615bb0a7c878d43c261e050b3154f4e2bba3320b1e9c30043d9217e7040b8305c3bf608070f0387a1c108e160705648332415121e8928e9da34c3f5161d3b5a998b4c17bd7ed386008a1943d916ed3843e87a1c170e1dfb0f0385f9c2d2e0a971c04822cc5b6a16d3040158b4e18023eef067682034129a1da705038761cc9a70ac9066487a24d0a668d38ff88250291a7082b061582a2c3d161ddb0f6d854f42f796f538f6485c1c110e1dfb040385e1c2b0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd3dad854f4142616b30b315fd1e3a220bf6afa3c7ccc2e2e1dfb0afd922b2ae8f09dd34ed59d1e10aa08d90b925ed1e129221c70af4874a2968f0b1131a35cd1e16c6166ca9a3d21b4180163478f649c91c18ae08b70f8785e3c109e1e4f0f079f91c3bf61e870b8b9b5ec2b2e1e07052397234b48d7e478f6485e1c2d2e5c8d1c04905ec152e1e0705c39691e19920ac905448fd32e48f087d05599fe1c3ffa1f130449875cc16e61d370efb833bc3e661717054b877ec3c0e15fb0bc382e1cb91a47babfc3d3a1cb70e7b8735c382acc3ee60a370b1b9b21af70f0c37394356e1e3aae7286b5c3c7b24e50e1da90eeb9761c3bf61eed3cc35761e2e0e171732bd85ad43d6a2100b2c3c33b48b0f080d04a65e61e10fa17e70b4b8e024c2f60c9705038769c2a9a094d0a7a9cb029d0f0c01043e87ed410ea091f0b2f8257c12de737b0f265ca1ef4f67487055985dcc3ee60a373643c2bdcbcd60adeba43c21f4156650870bb7859bc7dde16992c3d98f4cc4f550878f6482acca20e08dd066e8337c2d32087d2e83877ec3d0e1ea7275d8f50417f616070bfd8781c15ce0c1734835741e10fa15fb067385f9c9d761d8705038769c7a826907840182b4c2c1a0c9ca883c7b2415667dfb0b54855cc3a3e16993b03c21f4980e1dfb0afd82d9c19ce1de70bf393aec2bda1d8705038769cd7f63d4104015301e10fa1e870f5385c5c19924ebb05fd8301c2c0e17fb05038781c15ce0be704738305c2bda6bfb0401853d418a61e4d044e87ccad7f70cbd056985834193a094d0676822f2fbf742fb043e577ee89e214f2b6fdc300410fa71fb32bd8e0241116169724a0877ec3e8e60bab8fdc300410fa171720dd8325afdf7087d0f5a82ad4b91a17870423877ec100e1f470b8b8205c13f21ef904599426c196542fbb47d87ad4b91a178704238291c3bf608070f0385c5c102e75bab47dda1ec701253bb27dd821f43d0e171723dd832cc108e0a4706298214c100e1e07040b9588ad6f71ffb15ca94eeae6f71ea70ed3877ec140e1697064b9b5ee7012417aa6bdc7c44139d757b8f888595aaaf71f1105e7595ee19665c9b30bd5e5ee19920ac9054487a24fda5717b84458214c1965617bb8dd821f282f70ab30459832cc11a608530a795d9ee3d0e55bb0efd85a5c70117a7b8f64826a42b52513aa53dd8f4c7dde587b313dc7a1c170e67b50efd8781c2d2e0a971c04991ee116608d33c3dc2b4c76dd587bb26983002d0f7169704cb8565c3bf608070f0387a1c3ff60a4723dd53eee3bf617870bf39fcec8f770c010f648332415920c0904048be6aa777087d0afd8581c3bf61e070b8b8305ceb775c5b0659556ee10fa1e8705c3877ec3c0e17e7054b9c6ee11660cb305699614a83771dfb050385f9c158e60baa75dde474180176bb8600821f415ae0a77048f82a7c2b3e1d1f0fa787974158a16990f768c0845a4209410afd8581c3bf61e070fa387a9c182e1ef91ea09086c129960bb84fc8d8a43df17f3b85c38781c84b56f3b860087b2410fa1fb5043a8575c2aee0b9f066787934158a1eed111087a9c15a229a4ae9dc30ec2c760a8b0ac58776c14567400a29dd58ec11f9793b8e9b877dc3dbe0bcf05629ad02a27716f70edb937c43d0e0b870efd8781c2fce425aab1dc210c572d663bae3582b7a8c77080104cc87664120233b0a51dc318c17e5723b8eca831441209623b8efd8281c2bf60ac71a595b0ee18c631a6a61dda0ec14260c630501821cc11fa1f5515cb5a0ee3bc608430571823f410e6160304ee82e5417e56fdbb5ed85b229fb70c3b0b1d82a2c2b161ddb3ae096f6e2ef6609ab5edc7ba413d25d03065854f6e3c26161304f982e8c15e61fbd047e85f6c3c86158b0f3d830caf3b715bb1edd85eead3b7749b0bde896ec15161e9b0add826343d1a16130eba8250c3c16321cb36dc7ef4f0021ddb05ed85f6c3c261613054587a2c2b16175b061d875ec11360cdb04cd827b489b7080114309356c11fa176304398218c15e61e1d0a8e87b0411e96f5b840085b242f220c6904c0874842c917b5b8b648782c17d2153ca5adc2a2c3d3615bb0f46826342c2609430eba9286a9ab71d030a8187872aab70ab30f1385a5c636a1e64acadc30043d920a410b2082dc42ee209a90ad485bdc3bee165d0b4c87d243d0e0b870efd8781c2fce3ec1262d9096c3b6d625bad8d827e284b7087d33da9716e10a60c532b115316e16ca539aba2dc5b442d3276f2b22dc75ecec55445ba51582a2c2b76167b0f098584c12661e330a818790c94355f9b85e597a6adf37158b05e585522ef3715cb05e582a2c8f37158b0bed896eab7371d7b1b8f87d5410e5739b846c82c92a7376ed30bdb58e6ebf1a0a9ca1cdc5acc8a557d9b846082602bb37087d0f438261c170e67b50efd85fec3c0e17e70b4b82f1c152e38090f42822cc17064ac0af4dc5b246856272aa74dc5b243f7a17bd04ee8577474b60a8b0ba5856ecde060cb10b0982fa4d9357c9b84019726e10a64940b64dc782c91a61d28ba4dc776c2fb61fdb05458562c3b160c3b04cd85eec62c1509b85c19ebc2c1371fbd137585ef2fe3715bb0bdd9e00415161d8b04ee99c6e2bba1fdb1f5d5ec6e3bf60a26ad8dc7b643d720802a58dc20042d9234332c8d8b7b43af6177b047d82a2c2b16178b0ba58262c3c562bd2ac8dc20042d9215bb0fdd82a2c2f160c8b04158b0cabc370b6116f35b86e3c2616132a008218c9436176304a1821cce66659bca50dc23f4643a0c3b0f058a1fa84371dc304015f06e8f2a0b24ae0dc28342a6239c0a60dc7854198a0b1119f985bb4bdd21ddeac0dc5e8c10c629eca40dc20042b760bbb05458562c19160c3b0bd58266c9c5608f93435823f42a72174304c0855d46a8173eb8f098584ca80208631d0e8283abbd770bd04c05b7ae3bf617fb0bc387c1c8ad565ebb8fa8784a8bd72f4106645e7ae131e2ead2cb55a7ae2bc60bc30b118208c50da0c3b0b1d82a2c2b16151b042d8776c1456179b0b4c833141622) (ReplayFast.packedGroup 6 0x16f1171982654d9ee1fc4befbc5b9415ca1d4eb6fbc7e3c9bef179d0aee85bc45c6679db0eed82f6c15161e8b0bad830ec3af60cdb04f6821cc2a3a1593057992cdc11f966f78b8b988ec192d7af78bc38789cc7796af78fda821d413de17110f2687b4c3d4e6e810ed35b3de44e20bdaa67bc75ec2ef60a8b0ac587bac15d64400ac7bc223c199e16e52bbb5c3de3d92087d055987c4c11260a930e9b877dcb36e0c1eabbbd01dca0ee6d76a3bbc21cc3af6177b05458562c2b76163b143697eac3c2647cb190e5b5dea2ee717724bb9a5dcc0ee0b4f0ae7965de3da66176b4bbd81dc156d4977b03b8595ae2ef60770667545dec0ee1d4eb0bbc7b24c4ee1f3336bd9cadc18a61e9704cb85834b5e217fb040387ea415ce1f670ec49df4ac4ef1ec9055985c5c3bf617870b4b9fedc3f52173d0a79873cc10e61d7b05458776c5c6550778bfb981decb822e32a03bc2bc4ef6d7fb78f6485e1caad21d890fd45dede5c661ddb05ed82a2c3d160ceb0ebd827ac3d8a6919043958edef4ae1d650eea87f5413ca16e50fb282b94e96e44b73f5b5e6de154609ceacdbc7ccc2e2e1dfb0bc38789c3f520ad51b3f5fade10027b370acc876643cfa1d7d2df38303a8d6f09e304b65eade10fa0bfd0bfe858dcd66d72b7843e8314cf93562b78600821f42f321f990a879a2a42df174b7b25b87a64f66d64b7b79b912de3f3a0ae1305b562de3d9217870f1387ea415aa1564b05bcb8cc100253370b8097a9ade6f673705879ecdaee6f17253b9487ccace6f75370ebe9ecde5c66179d299b5acde2dee663aa59bc284c10861e12a99bc776c3fb60a8b0ec58322c1996381b32d35d4de8a6e55378a8982c4cf78d4537aa6b879f4ac6e1ddb05ed87f6c15161e8b0ec5875ec6d8e1cfb0bdd9480410e55637ad1b9a404d12e7da70b09568de2d920c492beb908dc12d22e1d1b63508de177a6fd70b09856ec3b760bbb0fdd82a2c3d16158b0bc58322c105616db0a958592c1596153d28609b69adfaf0a030b019eb14142557d78b649875c3bc6160326eb82a2c2e960b3b0a7d82ac4db4e096905de8d89cd9ad4dd78b6d875ec6d8e087305de82fcc2a7a1cfb1a1387a2c3e966da6b0ebd2c6cb5ae0a8b0b6d830ec3af636c705de854f46f8e3427334056b5e2d92174b0add82ac4db4e1e1304b482e8c177a6cd78439826b4a9060b7aaa6bd9d5c11fa4cf1190e830ec1476093b0bee82a2c3d16178b0eed87b6c17160bbd1c0d9bc0c2a7967578400826642b321d99042b87cdc111e1d8f0fc78293c17ee090f0b0785e7418ba0aa30f698fbbc8e22558d1a5982314181e1ff70628824142cd61e6b054587a2c3ad61d7b05ed9699c18897a5784009799c3d3209990acc87664173208570f9b82c3c3f1e0c4f052785c043cfa1d7d302b83384d0af0b79242bc5eac2b1617db17195815e17ee47e70bce9a404fbce4717344b8776c17b617db0fed820ecbd4e0a8b0f458562c3b16178b0fd08586c2eb60abb0ebd8db1c3cd61cfb0f9d8332c3e3609ed04399c8ec2f2a1ff70f1a82314ad2e1e13057999132ad2f0bc30ef18548c17e67d670b498264c2dc6160f066a87f9411b20ca504fc87d1c118e1dfb0bfd87f1c2c4e15c533a35a25e2d921fbd0bde9699c12d236c705bd82a2c3d16174b0f6d822c4135a153ca38bc5b242c260a1305e19545c3f7a09690ab485f7417ba36c7393582a2c2cd60904aa8bc776c17b617db041d97a9c15161e8b0ac585e2c3f420c7b0ebd879ac13d60bcb0f9d879ec3e360873391d8548c2f2a0af30ffb878d4104a163304628583c2ea61ea50ff28236410aa0ca50f24827e429e21f470463877ec2ff61fc70b1385714e7356fe784ca876542c1e1ff704629b7ea8fcf16b30bce90f9ab7cf0ae30622875ac15160b3b0add96d9a87cf6de73ef3c2b84bd4e4666b6f3c5b24b9ce56e70fde85ef412d2150b0f05858f43c6a151b0b8d82a2c3b16154b0eb58332c188a1e31045855b9e17b61fdb041d87a2c3b16178b0a95879ac197617bb0f8d9c8ecd6cd5ce78b64857543cd21569053487ef4f00265ad0eed85f6c3fb60a8b0ac58762c2a961ecb0ef587cec19961f09045885694c34e09532db3c548c2c256b678f1a8242c14261663052882f7451757d678ef187b8c17e61f850aaa8264c1162090f0b0782e443bca08d9042a827e4dca21f473cde82fe2bccf4e6717195b99e81820800a733c776cd8ce0a8b06458e06a8ccf1f9d057093e9ab4cf1fbd0bde85f7475d57267842e89684a7b6445aa133c55a453d636c6ae33c782c2a796c67840085b243bb617db0fed82a2c2b161d8b064582f2c19960ab136d385e4418d209810e90829229f4f16c90fde8871c12d20bcb05588562c11956ba78fb282b9418dd73a78b1e826b410e615f305095f69e14060a12aed3cfbbc91596da78476832c29b4f16f10bce85522ab4f09f31d2d5969e2d920cb105589bd6c12d245aca4d3c7ba413a27d9b0b245869e19c60ae30f185fa9e3e5a50bcaf53c5b243bb617db0fed82a2c2b161d8b0f6582f2c19960ab106349bab2a54f08010b649d09c133215990ecc8743c1202170137138776c17b617db0fed82a2c3d16158b0ec587b2c10561deb064d831ec3af616fb04a5879ac1796099b0665832c415627d2704e485bc4dd597d278b64874a4805a0be90ef4877443dd20b532d8587fd43faa0a8d0f3a82d44d876150504398778c3a156e278b6485ef45c6625bb11dd82a2c2e960cb105f4874a4185648d30f458782c2a161d4b05b5831143c6174278b649071c18521db32ba08e05c18760a3b049d82a2c3d16178b0ba58776c3db60b8b0bde9d6342a7a4c932de35ef1e2bba644cade3c26b4eb816bc7861d858ec12760a8b0ac585e2c2b960a2b05c597a6a9b8f5741061d858ecba760a8b0ac58776c1456177b0fde85b245c6635eaa0e3c5b24702e5741061d828ec2c76093b1a1982a2c3d16158b0bc585d2c3bb608bb0add87b6c14560b8b055893d04898e0be90ece85ef2898f16c90e94825a414a2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171115b085f9c102e0c170efd8201c3c0e170704238581c477a563f85388b08492bd463f8f64821f4905e16e53cdb96f7cf7be6bdf0f7682a8c3a461f230fa782f3c2b9e17f706678200c2fce0817060b877ec100e1e070b838211c2c0e1fa911de922b4febe094f1f798b8caf7bf0aa3055b56f7e15461656b5efc7b2410fa0aa30e9187c8c3e9e0bcf0ae785fdc199e08030bf387f9c102e0c170efd85fec100e1e070b838259c108e1fa70b0387ea4477a48ad2d6f55b7e2e0e333d0efd85e9c11995adf8fa682b3c17ba5cdf175685b3c2dda080d29375737e3f7a44df04a79fd7c2dda769f0b675137e668209510531856eccbd60a8b06458766cbf12174cbfafc3004198a0a71063887d4412620940b3afc7c14663a16950ed19e1bc3c254b5fb53787b22e6bf087d2e358200ac6bf1eed052687a9c2b4e1dfb040385e1c110e4e00b2afc5c1c2e2e3dd90f5a85ccad2bf0a7124afc23441281715fbcf585a3aa2bf16d11eec87cd43e097e5fbd7b87b22bcbf1ec91f6085f9c102e1dfb040385c1c108e4cf30e9887ea294bf71ef0f645c97e1802087d04a687a9c2b4e1da705d3877ec100e0a070f0385e1c168e169704438325c2d8e23bd1c04831c43df208b30f508570c2f71779faf8f875941002419f042e98e7c1332159906279ae3c873d639faa9b94fba873f080104cc82e641202170105fb87f942c1e0af104ca87f1413d61e8b05258772c17b67f8ea0cfd54dcad3e161505fb9c87a9d3f161504e75da7ebdd20aceab4fd81dc100209990acc82e643afa0c150bf28583c121e09953d5687bac13d60a8b0f45877ac18f60bab0e8d82f6c16f21e3505aa8db1c2aa61fbd0fc482e92be3f6c6f0fb2954dcd63d771f8600821f4695a1ef93d8fc2b6419b23a28b58fc3174d5de59ef390f54c7e3bbe16ed2b27820343d4e1dfb3f375347e2e2209cf0fa7998baca3f087d0af185bb4ac9e080d0f5382e9c3bf61e070f338785c2d8e0c6d0f7c87b0c13c5561f8b5982d542c7a630d2b1d8280c99e14a1f84069a07ae43f2e33135d8776c17b617db054587a2c2b16082b0bad8336c2c960bcb04f69af3ad03f1ec9043e82acc2bc616ed2b2787a9c3bf6178705b38339c3c2e7e6f0fd4857b4167a0c9d0b6182c2c13c553ef842e917bc3bb6594f05458db1cd2020c3b0ebd8b3bcbb1d45ef842e984bc9b1d59ef8400824042e0276eeb8f7c7a9c2b4e1dfb040385e1c110e1fa911de9e5aaeddf2e330bed8562c2c960bcb0f709369ad5df0801303b826642b320b0f0ec787e3c149e09010f3e9a15c3f422e330eed82f6c2fb60a8b0f458562c2eb6152b044d8336c2f5609ed0bbc8788ceade564f0f4785e742bba16f10a8e8247411ea0ccd2cd682f3415e61d6904ca968baeadf1ea70ed3877ec140e1697064b85e742bba16f10a8e8e024ee81416f91de9ff2afcdf1ec90bc38799c3f520b3d0e98825b2ccdf087d055987c4c11261f32b537c5e1c3cce1fa92937c74c4167a0a6ca137c2034c736564eae37c2d6413016c6f862e924bcb25e552f343785b94c0ed786f8bdd92c2c6811686fa69793abc825e0c370e7b85e3c2cbe083f0f1f85fbc2e22664f2b278577c2f3a15dd0b788b8cc4d7679db0eed82f6c2fb60a8b0f458562c1056175b061d875ec19b6164b05e5827b47b8e151d35e78580c15ca4dc50579968ba9d5f0c010f64821f415661f15054a82b5c14ee1f0f048f82a7c2b3e16ef0b8882b14cc9e564f0b8f942bc3dda3d410aa68253439ea160d0f068cdc2a15f1d1f283697ba410c60a630bd18776c5d5a0a2f0545933c43bc6154b04ad830ec3af61f830b218c85cf6a25b9b0510830c29a5f09cf0fa7904baaa5f09e5303b9493c2d665f4eac97c2c3c3b1e412ea497c267c2c7e412ea897d215c2ef1612f8b599f53a825f598f0ad985accbe9e66cf241782b94b45d662f85e78573c839d7a2f8b7d958eab45f179d0aee85bc45c661ddb05ed82a2c3d16175b066d821ec13da7bc7048e85c0c2f25782f8eed827b41516175aa417cb8cc3bb60bdb0bed82a2c3d16158b0645820ac2eb60cdb0b2582f2c13da45c135e7c20042f3a15dd0b7897a6ccb5a091d0fa0878843dc14dcf843e82acc3d4609a30ae78777c2e2216ed1a455273e3da63eef324891c44ac1d41cf8bfb8333c156e16572ed353b3ef30e76cf959682532ad9f09cb0f8459b3e10021e99042b87cdc111e1f8f052785c04121e3eef0f6991c44c92248ad2b0782fdc2dca2e330eed85f6c1516158b0f6582f2c3e1216f10bce87922be9f0801042e82794fa9e09990acc824042e02434f0f1185de4d05617ab195685ef2869f5f8f17195f53e2d92594f0bde87ef488b6150b0ab48968454da1e34aca7c776c2fb61fdb05458562c3b160c3b0f3d85eec4b421e3305058584aac9f16ed22c35993e3d4e0ba70efd8781c2bf617e70b639583aa49f085d04f29a404889e4d8f0eed82a2c18761d7b12d09763a889f0801048085c04bf1e1fbd1b6382a2c189615cb3fc7c7b84438d5f8f8eed85f6c1516158b0f658592c17961f090f7082522d71f1e230bbc876ac2f560a8b0ac585f6c94555d8fa9ed821cadb1f241b0f535363e10ba09e5348087ef4e4ce17dd110e5663ee1ee553736fb9863c3d324df6b0c7c21f4b01e708f304785d5c2e22179d0aee85bc45c660ac50f698776c17b64711324882a2c3d1634ad0f7c85d6c3af60cdb0f5c827b410e608030a8e87b643b261d56b847c3004d5ee087cb047cfbbcf61e090f0bdb922b42de20ac536fd831bcd74e77b6bd87c21f43da6471132489383c2e22179d0aee85bc45c660ac51a568776c17b61ef9054587a2c3d72175b0ebd8336c100609ed043987b642a3a1d930edb5383e2e22720f26fb5583e1802087d05628d2b43df21eb90b5c8c2bae41f080104cc82e64dfce0ac50b788b8cc69660bdb0b0787a2c15ca09eb0fe25603eb1ee67f727fb97fdc2dca57770f9b965dc121d5ff785a782adcb2ed4ff7842b8595c2dca4976b3fbc2004fbee577704cc82e642c1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010f64821f415660cbd4d1087a443b221637055485d5c3da609893e7f85c5c3e2e1dfb0bfd82d9c19ce1de70bf3955a418ce15e70af687a74147a160d040682ef410060bd7045e8b34c5d5a0c730f2b8775c187a1e630a7a85cb33443087d0559832f4c9fe16a304d1829cc3fde1ed304c4933fd30421f494ae08261c170e1dfb0bfd8781c16ce0ce706338579c152e15ed0f4e830f43e6639ad0ac682e34125a0adecc10c30041812c0210efd857ec16ce0ce73f2f825042bda0ba10f4e700863d0e0b113cbd7ff063d920ab3046e83374186e1cf70bc78597c107e1e3f0bb785fbc3da609890b4e8339c15ce1dfb0bfd87a1c2e2e0bfb0ff38bccc9d763ec169e0c7ad4c2f593c184c092b0c2b75a3c18ecd85d3387831dab0bd582a2c2b160c3b0ebd82eec5bd9adc18f6482acc15aa16d52c566d7062e2ed5c18b5a85ccb2b831e8772e0c7b243e920ac9064488a045e65b9c18f6492dfc156599c18ee382f1c3bf617fb0bc387c1c82ddb1c191a582e24b98216c9055ebb3042d661e0b0a858584c2b761dbb05dd85eec15161e8b0ac58762c2eb625d30b558336c10f617ab0b8d827b429f21e3504ca829a4173a92c1044187c0c163992c1adc185e4c1639a2c1860087b2416e21d770b5b87854198a745af660d1ddcb7565fab05458322c1056161b0b6d875edd18216130aa1823e42f56158b058da5d03d1831dbb05dd85eec3d16158b0ec5854ac2f56171b0a7c823e410e6179522556fd063b565fab0a7c82c0dae8216b304858782c82e678aaeba0dbaac10e59741861d8f71d0e825c6705de61d0684ce16c8fda0c20043d3209990acc82e6410ae1f3705878223c2b1e1d8f0fc78293c3ef21dab05d585eac15161e8b0ac5820ac3af609eb0bed82eec2c2616c90f0abc5043a5264ff0b078339552820bbd05f6877b41449a9418b648e96c2fd24ab2f8a0c5774177a64ff0f058583c10e60ce50ef89a7a3fc8308014320826642b321d0f0ac787de51c8360ff47007d9062f0e08470efd8201c3d0e1ffb1799823230c836aff0f0abbc042cbab24104ae82e3c113e0a5f051fb8c0364838241048a85c3c2c3e1f1f0f4fbe80304831ec9043e82accdffe0ce50bb2bbe0411ba0cdd061b85e3c2cbe083f0f1f85dbc2fde1ed304c485a7419ce0ae70f73877ec2ff61e070f4385c5c17f61fe70a93ace043d6a1d350b99985ec2aca0c5326197be0618028f810f20b8e031f031ec90559b4e051e020895064a82b5c123e16ef247f826243c4e09270efd85fec3d0e0bfb0b4cace06a68e0cc8e9c0c21f43ffae3818f6482acc1712f98104ae8237419ba0c370bc787c7c107e1e3f37ff85d942fde1ed304c485a7419ce908105737e60610fa0ab37b4087c4c11260c9305b9874dc3d3e0a3f267f9bffc2eca0c1f04c499b6c3dba09dd3dff85ef4147a169d05888d12419cdf6818600821f5a9021f99062c8315c2e1e1f0f05c78213cdffe0ce50bb28783c2a1e1ed304c4825943c4e09270a93877ec2ff61e070f4385c5db9031f870bb387a5c3dce5c8d36bd833242f1a77d2ea40c7b241566e301048a82254192a0ad7044f82a7cdffe17655440c5bbc3da60989247f8789c124e90818efd85fec3d0e171705fd87f9c5e663ec111f783323de030c770a7b9656cdffd8f018600821f5c6020875053a8575c2c3e0a5f37ff85d9413de1ed304c487a7419ce0ae70efd85fec3d0e1f872e469bef3c6030b896680820dc3fbe272111a5833942eca0b6f450082fbb9a0316c97d009bffc19ca17650e8699b6c3dba09dd3dff85ef4147a3a5b0545856ec2c26609b047d85e2c3c561d290f1eb3804f56e64ff37e5875bc3da60989204685a649afe7352e700dedfc2ead8e018ed585eac1516158b0bed82eec3f7a17bd2ad38784bf40316c90e8a8335c193e0c2904d9876cdf0018a01ee008bcccfbf63ec10bf38205c3bf608070f438211cb91a43beee00c581c619a6b7af600d73642a360b1b0b8d82a2c2b161d8b061d942cc2f5617bb27d5823f3f003e8015c00c3394c9fe0a6ecc00c336c3a39e801ae6c88d2c2a36171b0fde85ef415161d8b0f6e85b6c2f7642b30a9e87d8c2c256fff91a587ef42f7a439b23bb99dfc74b57bff84008776c17b617db0fed88d2c59a60a8b0f458562c3b160ce50bb29acac1356175b0ebd85b2c19b617ab0bdd831f413da08730b098784c15c6150305818740c3ef21d1d055c828042fe16aff8b6482f242f9278fea97fc5f9c2d2e3ec118845f3fe2e661f3304459747299ff1eb52e468d7fc2e6564ffa0469b4acfbf578ff8aee99b6ab1ff1dfb0f13923fe3da609890f32543fec1561ddab07fc76ac2f560a8b0ac5875ec2fb60bbb2d338584aceff0a8b0f058c982f6ff1699283e56dfe7d820b1114a852dfe2f0e16972efd955a2c6ff15d525858584ce7961e12b6bfd7234c7a54d7f9f60820343fce29ef04ce515fe10020bcb0bd585524129214f9047c85b04a379417f8b648572c3bb63cb2b73fd8edc8cfd4e7f85599e9fcacff087d253d82aca8cff08693bcf5e9fe3d6a5c8d0bc38291c3bf61e070b8b8565c196608b304698adbcb5e1747fb1e98ad82a8ff63d32606591fe3d0e2e71243f5e1fec7a63eef2c3d921fe10fa1e870ec382e1ccf6a1dfb05038781c2d2e0ac7054b8e02413f21ef9284d822cad77f0c011b14821f2e77f16ed1ef954efe100215210ffa50efef6e60c00bedfd786c10015dbf862e9adecdbf54dbf8b6a853caeb7f087d215f966fc695a5b1b0f7c566fe3e8e0cc70efd8201c2f0e08872b00506fe14aa14f2bf5fc776c2fb60a8b0ac58322c10565f9ab35fc31742dda080d2b279993ce4bd4abf8b6485fa413d25b0ab15fcc824100142bf8bf38205cb97f1dfb040385c1c108e5600aa5fc7bb48a7d64bf8400918fc3d3209990acc8215c3e6e0b0f04478763c3f1e0a4f269f82a3c17ba5b3f3d9f82a8c17ed7b3f8b7285de2b67f1dab0bd5983241516158b0b6d85f6c17760bbd2e338584a9a7f1eed229f82fdc2dca512ea29fc3004158a) (ReplayFast.packedGroup 6 0xad7053b8247c153e159f05178747c2d320cc50588b63467bb21eed52087a34618021ec95fa8a23462c820b710bb885bdc3bee17b75068c5a643e921e8719469bb4b7ea30c016da8831042c6e1d370f2b8775c3aae1699066282c447bb21f07044385fec100e08976ad076d463a1aad510b4c82c4546a27ab769a8993fc3f9dd3518662993fd6c22156ed1a8c7b7c115e0cef0b6887bb4198a6f5305387b5463bbe8d50d6a8c3005d2a2087cc6a8d93fc3ade0c6f0f698203520a209894d50afe430aa31e270493877ec2ff617176ad07a5463f6a08756e28878bb12a316c911a5ac04531c21d290b74aa945d7c1c15185ddae1442b161d592b9977946199af851472894ccc2d66c490c728c200418fa5fab05458322c3b36174d562882af5c0a24777046aae1442ec61612d528c300410fa1d0d75c887ed410ea15d70abb8247db8a20ccd7c28bbf843d5ddc5185cfa7146198a0b1131af6b146177a3a5b54a08218c2b1665eb0bd5853e411f20cc10a9c82603f0a31f2d2f746e1462b760bbb243982a2c2b1617630b7d85eac3a160b43047c641463c2a408cf028c5acc13e61df331bf8b0243c25bf91843e98f4c7d823eef2c3d87a1c3b0e0b8733da877ec140e1e070b4b8769c152e38090f26822cc3b064ac0f5c8c33155e220ccd71c8a4e443e5aefe1055764e46e29a171ef1c8c2c457d22dd914a4887cb5dfc2086eeec8fd645de221f2d77f0826db9b2316990f0a9f90beb230c010f64b66443d2209910ac887645652216ed0b4cb4a43b323169905c487854fc8663d338a68fb05c92273530f6e97eac3bde0bbd0545a2d8474b5be91843e877f42dee179d0f6e82ef42d321e15051e824f48c72477745b087fbb8d230c714348c5c1c110e1dfb040385f9c2b4e602ad548d297cbcbe094cc548c300465021ec8d948dc53417add291843885c1c3e0e1dfb0bfd8799c178e675f052c853e42f5660c90ac582f5c1776080d39a38584b2923714d0bef79246b75653336248c2354127a77b3047e905cc43da0c3af448c3004197a15fb0e838339c3bce09410f44826742f421531045e60246180215fb0673825043d121e9cf788de2342eedaf11d160830043d92087d0559bf4443e26089305b9874dc3dbe1eed0b4c82c443c2a3cc13a2d8f764cabe08870efd8201c2f0e15870fd4833243fe2491cfe88c2acd3a22dd118fb99eadb3a230c010f64b04443d2209910ac8876a43b021f290eeb87bb42d321e153a2d821c42e0e1f070443877ec2ff608070b4382f1c112e675f7088d4bfc3a4a0a08e088fb8443a3e1eed0b4c82c4548223dd8f708c5a6416221e153f21b58456c231eed4e08758463ebe1e3d05de993fcc7a609dd1f6091ddce6a608d506718584c2b760bbb05458562c1916172b064d8766c12b617ab3d049b4242fea2b76ce08e90447bb223bd0bc38211c3bf608070f5387fec102ee810d208c5c1c110e1dfb0403857ec2fce15a77408cfb04f381a8118a7c823e43ab2155919aa6c047878225d30a7c82a2c12b215bb2fd58584c3c2633410631bd783dfc3175563f091ddcef660ae30b09856ec90e60a8b0b1c96e6b8fc316b3255994ccc2b1616390bd5823e3d7c30b8961f0878bc115e172f0f2b828bc2d6e16990f0ab578387c3c3c112e9853e4151609590add97eac2c2633412dd5bd786643a090b33997578610fa0ab3204698f4c7d823eef39a9961ec105e1e8705c399ed516c21dfb0f0391ddc2d2e0a9706058e024f0f608b2c0f0d7ba42a5dfee18600821f43c821799042c8316418ae08b70f878213c3c9e0b810f0a85b25c1c21e0f067288d2c2d32b8e10407a63843a5216e96970877ed69c1d2e18f6485e1c3f521655487082f1c2ff61f070588833147bb20cd1053885a3c2dda596ada70c2a1c3d0e1dc70588833141592675f1ce38282371c3165961e0853e331c3082b0f1582a2c2f1615bb047d8584d7e821e12c870c331541c1e0e18ee2b038341c30cd10f82703861712c56104c482a242a1e176511a5a3d843a92d560c7b0c7b2415669d610fd485e1c148e1dfb0f038289c2b2e8b6123bb8302c29e60853052a85c9316c316c92dd58277412725fab05de823e4151617ab04158562d52821d28ceb0c315410120b250b1385fec130e0b110564755863e6a5c8d05929ec6c2f0dc5618b4ca658418aa0809215e82c9332c3c6610b6487b24156616530f698234c2a1e17652fde877ec2f0e16970fd4853cc2dd21cf30e9491ddc18560a2b05aa87a2c2b1609cb05f582bacdc55c661afde877ec16ce0ce75ce0857b43d3a0853052a9df25a0c27736d930c30042d92087d04e4821a563821d65067285d942bbaffc14830879043f320c59062b822dc3e1e084f0f278783c2a1e7e5f04c487b4c3bf609650f4385c5c124e15270bfd8781db901d0618bc68332320c30c010f64ade842c820b710bb8826a42dee1df70edb85a643e921e8719469d9eb6f430c010f64821f54b420875053a8575c123e095f0baf825bc13de09890f6987a7419ce0ae70f73877ec2ff61e070f4385c5c3f0e1e970a9387ea4b91a3809056a87d242e6609250f32756863fce1e971f609b5eb4b431ec9043e82acd6d421f1304498324c15260b730e9b833bc183e70f7267f826255d4217fb05fd87e1c5e661fa923dd82b54b1fe1e86d750c261c15ce797b0bc687a736d4392a137e5859bc3ede1d57204687b4c13129aa16d50dbf4ce6a59aa18e9a972343f0e08470bfd8201c124e0c27298964a863d920ab37c5082254192a0ad7054f85bbc91fe09890f138249c3bf617fb0f4385c5c17f61fe717998fb05a7820cc8fc50c21f56a420c534990858dc3dfa1fef0f6982625fe421d352e4687e1dec8217fb0492a2c83fe43f3210b9782155ce421dfb05a382d9c19ce58b70af687a743c1a1db8f390c7a1c3b8ee5c10664824943a4a2f331a8082fec2a6a17fb4590c249c3cc9f3219f7982ef4147a507cc990d93fc2eae1ed304c4a74843bf61e870b4c9bef33a43087d05b38339c2fce15ed396087a736a43))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c1b05c18c4bb1313da890aa2832d42c260a1305e1a0624158a09cec0c4c3314158a094f05e78573c199e16cf053185bb4101a0c5d5b8482b3c129a1ea70efd9fafcf30efe090ea776a2618021ec9043ea32243f6a08750aeb855dc2cbe0ccf0b8887e7c15460c5d0b768793494be7ebf059482a64eb1a6f3ac644c30043d92ee09584485dc411e20ab73def85ddc2e220c5d04069593c3d4e1dfb3f5f8339c4b5a17bcd844e1c24179e15cf0b2b85b3c2dda080d062eb9c256e128691554882a6452c27ebf7b84dd634159db709b3178305582121d4ef384c2f0c2c261d450aa761c2615460c010f6485c457212a3090f48826442c6e0bd70b7683174101a86910fd868c2610fa0ab3688485a8c3d4609a30eef85bb418ba080d1ede89f2c9b9e0adf0f68828f42f5e17bd0ea2a04248001b909843e82acc3e2608930bef8585418ba1f333e609593ba21316152edf99afc3adec109bf5fbf82302130a6305097f8264b7609f105458572c2a91ee098f6482acc11ba0add041f825cc2bbe09cf274f9e6dc18ba1711328f7e826100216c90eed85f6c1516158b0645820ac17962e1304c07482768121ddb0545830ec3af625a163f88204c126615030579823f43ca60872c604e1fc55fe25d3ada04c7ef42f7ac3f14c04a51c42b960a8b061d8db1c2c16c7f0cc04c28ac91a6158b0b05858ed8fe1f0098b3d9ab756ee1d0098eed85f6c1516158b0ebd879ec10e60af3308077fc6aa120863287f7bfc6fd7e23bad7f8c5d150fe2234b061d858ec1516158b0ae5828ad28e1c7f192d0878cb0fe31fb90ba28a1b548e1dbf18ba89bfd337e308010b1e9542410e60b4d04f982eb414261d210ea287d141861c3f1e97885b2307e308010415830ac3c560a8b0f4585e2c2b961ddb054d823ec12921fbd045085fd417ea0a430b1e8e5dc1025d9f18400a1bc410560c2b051582a2c3d16158b0ae587a6c3bb60a9b04c585524129298f10fdeadbc49b8e098d0f4687b0411420980db78c20042e021d7d11dd87fd4183a0a8cc378c20053ee298f16c78856643b3282f179789de6c7655f2f18b64874a5a5e3417f0af482a2c1292479b05e560bc62f7a5b0b0eed85f6c1516158b0eb582f2c2a92f4f18b7885b243a524abf0f7482514181dc4f185629d6fb09e31f4529537e3c62d921ee90618763c791e2df70cc78c20043b6a0bb50546723c69b8e098d0b098204c168a1d033f5f87ef528e21dcd04f99f4ac3b95df71bf5f85ef33ee3099b0acd8562c3b168f718bed85f2d86e1b7718f3d855ec2b16178b0bed87f2d86e1877198e09593bf6e32b2d0afd6edc69c569b70edb8c5b1413499b718fb68248dc8e1ab718add82eec2f760a8b0ac58762c10560bcb0fedb0dc728e217bcc1b8c20042d920c130add876ec17760a8b0f458562c1916082b0eb5879ac2f561d290baa8591417a209810f2c9c5743a09e9718f7c9aefc13f1c9718afd972fc3ff5f1718eed9fafc15160c8b169d785c62cd61e6b054587a2c1916082b0ee5b59c33ce315bb05dd82a2c2b160c8b041582f2dace32d3b2f4d659c6182615bb693882eeb8ce37efb3c3f619c62e0e56415d38c77ec2fce4c0ccd38c750416a1ea718f4595b3b54e316c90eee82f74643a093d0e94749c61516158b0645a89c65a76457ee138c30ec5c122e50fe38e31c42d6653db22959e003d8e3749b0bde92d6c74b58c71a22d8caecd856594f3055651c6f68e16c8f238c7ee548e316c97f208567500e21529048a8335c18ee1d0f0b878587c3e3e0c9f0f4f826cc3b66ec010eb2ae00300e3fb4163d882574106e14f705c78227c14be1fdf051f89c8446961e150672993fc16ddc7b18f6482acd64c29cb1046e8337415ba08f3061b873dc2f1e165f041f878fc2f3a1e150b64b1ac42ede0ce55c7088d2d31c21d296f288337d436217ef0eaaa2d848eee093d60a88584c16220b6306718577c19da080d06368799c12ce1dfb0bfd87a9c3fce602ad0d8c26243da6169d067382b9c3dce1dfb0bfd8781c3d0e0bfb04138549c5e6609c5247f874d41991c6b18ee2bff042d92176511a5ac04531c21d290eaab794516c2080133fe853e411f209390f1c97cac16060b5949e08784b3963fee144a88759419ca17657e1883335bc62c6314c589bf2c3fde0c1f0bdb85d5c13de64fecc58c3005816208410620858dc3a6e0bd70b4c826243da6543337de702c618021ec967988590416e217710b7b877dd41a1cf318600821f50262a9315698821d414ea095f0baf87b2413121ed37b188339c15ce1ee70efd85fec3c0e1e870b8b87e1c3d2e15270fa48e024101217330fd48249415aa48fed698c7b4d7262ed517368857b416ce08e70efd8281c3d0e0c0717998e2e37263087d05598324dcda217ded498c7ad43a6a5c8d0bc387e1c3bf617fb0b8b8249c15ce9e30c098c25bc19de1f6f46a8778c65d5af850cf18c300410fab631043a829d5ec6309891ad66d8c613121ed3247fbd904124a1732e318c7b2415660895064a82b5c14ee091f054f8567d51018a318f69923fc3c4e09270efd85fec2e2e1fe71f60822cbf86316c90f6482acdaba2301d0e9485ba508620895064a85bbc2d320b115218d23fcaa0238b8c218c30043d92a0310f48826443bae17570b4c82c443dda17b104438201c2b0e38b8d018c30043d9288d10b4c8743416229bd1060087b2410fa1fb5043a82e7c12de1eed052687a9c3b4e1dfb050385e1c3b0e5b52cde8c21f415668dd10f898224c3dbe0c1f06778b0b43dda6f530b44833243d0e0b870efd8781c2f0e0a976ae08b0831ba37ab7327fb6a8418ddd5d18b64b33443a52082b0515878ac1516158b0bc58776c2b76163b047d8584c3c263dc705b18768c66b6fcd151608555d5aa21d0d043e82acd95a21f1304498324c183e0cef0bef933fdcda30989040687a7419ce0ae70efd85fec3d0e0bfb17999e5eb95a3087d0559a3545daa209a30ad1873f43dfa0a7333e582b7bf9a39cd105de8782c9b859cd184f9821cc15c60aaee668c5ba5d1a2) (ReplayFast.packedGroup 6 0x9c9520c82a2c3bb615bb0bde8a47417d2093d04398c87416f616430f4582dac3c89a419861d875ec2df63a5b047e821cc2f7a563b1f796a066f3b6291ce40cc776c3fb60a8b0ec5875ec2f76a7e90439680663bb617db0fed82a2c2b161d8b064582f2c1996381b7e5463fa62d92093d5a546dfa62d9217dd233565fa6199a59acf3f4c7d541889a7e98ea282b8c2c2587e985a29b0ebf7d316c9064585a2c13160a8b0f458562c3d361ddb045d856ec15360a2b0bbd87ef42f7a081304f9821cc127a163d0e9482f742cc60c7d0e8194efc191995e9a1cd9916bcbd3a4a90eb2830d43baa1fd50b728279415ca1f655e3487ef42f7a16dd051eb87a41786a268f0f4c21f41566d6e90efe82ff42ffa17730fb9858dc2dee1f8f0f2fa3da4eb1a663aeb74f8ba43e9e17f705e78333c156e165704e78753c18ba23bb3ac685b3c159e5da70406833b49d9d92e995969e61bc5d3dce90f8785e3c3c9e0c5d0b8898adbb9d30c010f64ac3a410820c410f488764417521d370bab87b4c18ba79db11dd9d63414260bd70eeb8768c101a0ced1af78886c1659b0e98f6482acdcad217a90f8a82254192a0a770f0f8247c2b3e16ef0b37bdda51ed3c2697cb47dda610fa1ed3062ebb5a418a679db11dd896eceb1a1613050985c7c15161d1f05018203416760ced0a918d7bc3f061dfb040187a9c182e094d0f038581cab19ed69bb9b87ccc2e2e1dfb0afd8789c2fce6bbf0b32795a6158ae168d2b4cfbbc939e6dfb35d37e5a6f3b625bb3ac68b8cc2c260a8b0f25859ac3d3675c14c78918ec9b8de1698b88b59a57cd2165f0bafb9aa37cd3ce69060f833bccdeeae69862e999bb9cd3f66911ddbb823ecd39269062e9273bacd30c010f64859042ee21f710ad4877dc2f6e1db7043e831743da68551238899244c4b60964e934f89a42d919269aedf9ae9bc4d309c9373f689a6f3b61612e134d3a6c3f860a2342786f1a63bb617db0fed82a2c2b161d8b0415875ac3b36095b061d85bec13361f3b0bdd8584c14260bc30501a21a42afa98f10a91621a61002e0690acc87664188a0c0ef034c300410fa4dc7047e87e0c148616436654b4ea53b521799062b822dc3e1e178f0bfb85c44131e34ad056285bb43e8e0cc70efd8201c2f0e088711de831c440fa0a0ee9d4c21f415661dfd0bb987dccf56e0a63043196e6c2f5d9da9860087b25f552d9a90bb8823c4156e17770b8885edc18ba1ed304069593cbf1a1e9cecd4efaa43e9e0bcf06678273c3a9e0b4f0b67831743da65da72b279cadc3b4e2caf3e7f6faa6158a17115c84b5aa4123ecea98b7785c7ccc9eb6a9862e9593bad53a6a90b2fb9aa618ba708ed354fb8258d53b0492edf875bbf5530c010f64831043d2209910ed482ea43a6e165705eb85d5c158a17110b7683174ac421fb0fe54c20042d9265a736d382ac4934e1d28e654c5b25a9521e3d5a54db9fc3a51d4a98ad6958ec60fe0b4cd254eadc5b3e2f0096c24abca43d321f0f064785e3c109e1e4f4604b81242fee1711706485f6c2b160bcb04a4b232418ba1615055198adb5e53cd2905e18584c10261d450fa282f558e520aa3522471ca7765216af7064b812376531ddb0bed82a2c2b16154b0ecd8256c187616fb05e582525369216af0400b8125f6920b4d05d685eb411421e3d7d04734a61002173141e4ae0a42b6a1db505da85ed43efa09d704bb8787c18be1e5f0eaf854043e02fc29046785c45ac5223bb0eed85f6c1516158b0aa58256c179615ad05d6825243c7af8f12fc7875157291d6298bcfb30a43bb60bdb0bed82a2c3d16158b04a58316c1796154904a4827c42de21e6f1a00b70a43fca09090ecfb13c43dddfc298ba28788c2c25dc298f6e820b43f9a0a630aa8730a62d921fbd0bdea40a42a9209494a38857a491a6160b050e858cb705308015be485ef5c192e0490acc82e642e02e02904a4a40a6677615caf014c5b242bd216c91719874a41856ea7106159234c3d16160b0a8582fac2b49b7c984008776c2fb60a8b0ac5820ac3ad60c3b05e58552412928bc90acc87665e9e18bc992d0b81258fe208130499b40242a061e53047e60f263d920ab35f6482254192a0ad7053b82c3c3c3e091f054f8567d1812e0490fa7b83242e2216150bed8562c179609490b04b23242dde1ed30f328789c124e1dfb0bfd87d1c17f61fe72b076fb261002f0c90fdc82b142e22ecc90ada82ed42f6a09d704bb8317c3cbe1d5f0b3e855f5b9921ddb0bed82a2c2b16154b04ad82f2c3e7609490a918584c3a8a9b4905d685e7c2ddadc48ee64ec1244776179ef664e432410ae1f3704478763c3f1e0a4f0f3e875f5f192e0c9582487a3bf19317db0ac587cec2a4616130ea28303b919309090a84be823e193a44955a48233d2193eff17024783263f7a17bd0f1e858f46d8e0a8b0ae58252528e20c2b0b15878ad07e21e8b0ec585e2c3a96155b0fcd823ed37e1fb498bd1b7fc473fe08fccda4c20043a42f8f0d5a4c20042d92174546048284c2b6a0bb50bda8275c12ee0c5f0f2f8757c3e02de490bcf88eec3bb617db5ca482a2c2b161ecb04ad82f2c175a09490f7487c2372931ddb0bed820ec1516158b0bc58552c12b61d7b05e587c6c175a15ad39d3825243c6a15557c78779262ddae6492456831747dde0c150f37bf82413e26f9b0bed79927b89216b5065a833142d5e162f05318767c18ba564f0f538769c3bf60a073cc38325c3cde08b30b2c87b4c16f20c390f77771261802080d062e9593d0d22aa910f5382a643bf65c1b6df8829c34893080104cc8566417ee174505bc761263b5617ab0fd582a2c2b161d8b0415a3dc360931615056285c44cd7de0498600821f51812d20973c485e643f3217f70b888263c2c2a0aa3062e82b14ac9e5b650e7c79e2610fa8989056b829dc123e0a9f0acf87d3c2e3e1615055183174158a17110b769593c3d4e1da705d39993c3bf60a070f03857ec168e17e7064b85b1cee3e09f90f7c828bc155e0b45148e8284c14064cf10fc185ee41006)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce50bb28583c121e0855055985a642da20c0f132885b8c3d1e29610b8387c1c190e1dfb0bfd8281c3d8e169705e38329c17f238090542826d412c64dbef53cc7594142a177905fb629e62cba0c010f64a8b0590f21e9104c8856443b021f290f2b8785598f21fa172389d5eb98f37f1b0f098768c2d320cc505d887c1c110e17fb040385a1c178e1587054282b2410aa0a08e43ce7ee50772178f0b2f820fc3c7e0b2f066fa5ee43f42e47126bd6fee6fe36d7b90b0967ee63e1e091f054f8567c3a3e0a2f53dca5ee3af739c395edc65ee62d320cc56c6869ee63f42e4710e8887d3bf7730a710f8385fec18ce1d2d0a968768c2dba78010f096cee6125e169972ec64ee62b76177b049d8f71b8773b339040060ee63a1a7f1b735c6f6e78d7216c904ee857752372609b04398776c3fb699d9640c8782c12160a8b0ec59e0bc1916154b041585cac1996b1390e949bf6c3fd209d1419c646e6100216c90ebd823ec1516178b0f2585d2c3bb61e2b0bde93a6d4e721d29589c82fa41682386cf35cc78557572c6b9fd5ca5ce56271fab9cb9cbfce3757316dd04ee857742d921ec96e5c875ec11f60a8b0bc58776c3c56a7390e94ac4e42dd214f1625c772e7ce72acb90a78ac4e3597316c90f648584cc1361ddb0545820ac3a5216e9625cc5a6416220ac90f438261c3bf617fb0bc38591c3f52a0b90b9a8595419d276f30497682e6e2060ae90568824bbfe731fbd3c008776c17b61e13054587a2c3af60cdb769c9356ce6559739c59cb9ce6f05ea7398fde85ef42bba3a5b04f682a2c3eb615bb0ac596f6c2c258b3984ee9e0bc3f79b3398458a69c41961933984a7824bc2a5e54bf582460ce6100209810b1882d0411820ab0f69cc200413ba1fbd3c008776c17b617db0f098584c15161e8b0ac582e8c15e60c3b044d8336c133644db0f0e82d0411e9b139fd1c82a2c3af6ee3904ee87ef4f0020bdb0f0987a2c15e6796cf71cfd8e42f7678010ec599c6bec731e130b099826c17b66b2b0f458740c2a069800fd1cc236c2b76ca390f098277415e6151ce51cc236c117615bb0f098598c2a061d030e8e688e63dba84390fde608e613ca9b58fe1cc56ec2c7608fb1ee3670e63b3a943977ec9ab0cfb7d8c39900d98afd2871b4398f43ae9c4c8fd94398eceaff64e936efd8e21cf67643c2584398eed87f6c15161d8b061d875ec2f76c8398f099606c2c25f039aa3f991fc19920ac9060087b2415121e891f779474b7fb31edd3c009b86b3fb31fb94eec7bf662f7a1fbd04ee85775d8e23a5b054587a6c117615bb0f098584c2cc6609b063e8740c16f60c8d0f4587ab4153653bed9ecc30043d920a711e6085c1c12821dfb0ff8936337bb30c0170ec821f33bb3a4710eceaedc41916098b7df482a2c2b161ddb2ded797663a1a1eed452c87854dfa69ed8dceccfbbcb0f5d9d999ad8584b33b31ddb0fed82a2c3b160c3b0ebd85eec7b8dd1d98443887041499e1d984c185f042fb1c1d98491a29651db21eed0f0aa7b66c7a63eef3ce08eeecb0f58ed9f3ac822bbedb30919051a8907410560c2b0515878ac15161e8b0ac585e2c3b5615bb0a7d87bec1316163b047dad364178616130f098b7b466b69cd90fd0a1d642a9d9cd984d7874343dda8a590437b1d642f9db4d9c46c8f71cd042286d0f0a82c44d6820cc504a78553cd0764c3b0509858f45ba588d9e06c82f3c2d9e15cf0588b83663c2aa0d98406afe4381b3286d0b098784c5bda335b43ac87e849c568a594bac87b7c125ecd910faf65d662f9ee759866287854d681c7598662a70430eb314f92bd58f8cb76b3770b143676d6615128a90cdace31c5f8e2439b127772d66172a4a3ac5acc2e5418c6520126e274d66142a169939df78d662f762aad398070d663ac6092cc1acc30043d9217710478831744776426f0bbb735663bb61fdb05458762c18761d7b2dcd85eec10e6164305719f69c11f9d9598bce85ef51fd208730ebd82dec2ef61f7b054587a2c2b161d8b040d8546c11b615bb05b582fac3db60a7b0fad829ac2c261e130afc82d8c11c616e31d0e85e8c3a061503602c87ee4158a8a590b88a496314b3087d0559877f42ee6dd10c92cc20042d92153d3dad978ac2aa6af196934827b57212a0990af4821143a3a08390a7887bc413e209810fcaa86643c6a1d652cad87be4118e17fb0b13bcc643d920ab30f8a83254145e739b0b37701662d92a599056785b3c3e9e0bcf0ae78253c2fee0ccf055b8595c139e1eed06628b8cc3a52dc49062e87e849a3e1d6520bf7ae661546a5993cdb9ef7cb7be1f4f05e78573c129e17f70667833147d8217e7040b8305c3bf608070f0385c1c108e160711de922b47bb2f708d2cccb4ed48e1c599c4ccac6641786291d0add82a2c3af608730571a89a313331f9d26e3aa0636333179d718cb49a43dbafe98d0ccc7d943a7217a4c0ccc7c3cc56dfe99840085b24f3b6201b05098a474966e0b63057185b8c743a087306118780c2c4616030481875ec16f6177b047d82a2c3d16158b0bc58792c2cd608db0eed8212c17d60a9b0f6d829ec3eb61e2b0bde8554c13da1d293dad877d43a3a15e90f78827c43aa209810e8285c142b0a2c0f0550b54643f42af19468ca3c65413297195c8482f3b41330c010f64826443b220bd70b768203418ba27cad78cc273c158aee08c78cc30043d920a4104d4b94632e3387190f878247d9d521f4ec38cfcc643a9e0acf0b6785fdc199e1eed0406831749d9df319e98c83174c56dd3198562b9aa58d51e3198b6487e8c743ae5e9628c85d543eaa0873047d85e2c3c56b4a8c68cc21f415661dfd6e88754662fca161505a779466156e0ac56b3471467443289190bde974ec3bb63ef3047e82a2cf45eb618c48ce4464603a161347f49a403223308015b0ca3fa42c7a0c2b051587a2c2b161d4b05b5858ec11fa1643710c879136c33080104398c87416f61f7b047d8290c2c861e8b0ec585e2c3a960b6b0aad87bec3f361e2b0f22b32a5c43316210518688662d92) (ReplayFast.packedGroup 6 0x1d8705c3877ec140e1e070bf385a5c3b4e0a970f0aa94943ddaf924d292c75dde40a3ec143027e49610fa5b7f1c04825347a826a6b0459724963d920ab37f628237419ba0add0b2f820fc3c7e09730b4cba09419be1eed0f0aa90452f72cdc505978332587828624cb12c5f9c3bf60867050bb0d630c4b0c01043e8e2e43d1217ef72128577d784a0a710468be09412821dfb0b0387a9c3c0e0c171f60adc13784b0ac504e782ebc2eca1555061c85b8c6dda1779132887fe43c69e4258f96abc642ecac0c505d77e096180215fb0673884ac1281e825c21cbc8142bbe16ed0f0ab8093604b0c012e0d8baec1299e0258b6487b74177aaf190406b77150d2217ef0bb2aef14165e33417882856ec2f7609c90eaa82a2c3b163a5b0b8d97463778b0c010662b1a4414e215310fa8825042bf676cf043e8578c17f617fb04b38245c18da08c304f177716717209890f4397b041539cdc58f438761deb8b1dfb0503857ec2fce1da774086971618021ec91abda6714128232917408667162bf6dc010efdb2716150e1e8778e2c28241591b1c58600857ec3cce3c22f0e2c57ec79821dfb5ae0607162a620a6cff62c7b241566e545048f82a7c2b3e16a90f39855cc2d321e157d6287bb42dda1d1f790285c7bf58b0c014c62833243d0e09870ec382e1c3bf617fb05038781c2bf617e70e8b8769c152eb4c50ac0bdd142d6a3ec10aa6956ec19660af505296d3161802087d04a087834149a094d0f418200c15860cc37448663163d1209890b77bdd14158a0cc50fa7828bc155e176561e0b0316187215551b768a4742ef21e350add825643ff20a8b61387dd161802087d7ea285834101a171f79028747da68a09410afd8581c3bf61e070f538305de68b08031f608f503a68b087d1690b111411a20a8310b8829c3fa8b0c0146a2877ec2bf617e704a08fb045a418d45860087a9d2a0a094d146682503ca8b0c010f64821f42d328e450fda821d414ea9e45052687a9c2b4e83850efd8201c196a178706738221c18e21fa90b0c82a2415399e458f7685bb4173ef2050fcf63917848af484fb22c7ef5c6b217dd0f098584c92121fa318486191615161e8b1d2d8766c18b61cfb05ca85d34d3518a458f6485c1c110e1dfb040385e1c2b0e3286e122faa15030acc457622b976415460bcef622c7b7df20a0acee622c7ee5c8e2c04505c6820343c1a158d7c22a6a13888b08d12b6f829c3f08b08010befb41142a82fa850b1087855070a34c70b71821bba08b0c01448282505830a15fae022c30043d92087d0559a8e143aca63d341c2b8e143dda0a4d0f41873d5120a0cc90f43877ec2bf61d070bc382d1c19ce09410fd4824c42f420ac30401856e41926f630f1c2c7b7cdfa5a385c6c2b3613870bd1d9053860e163d921ea70ed3b76163bf60a070bc38761c650dcd858f0aafe431b0b0801043e82acc11260c930f6f87bb5c30a15410e7abea14149a9c5104908769c115e0a076f028761c19de1e153cbd78617120a809160c2c785468918185860083335e40a9a850bef820342ddad9050efd82a1c3d0e1ea70f0a9e5ec15920a4d0fe082823f50b080104c08bec42dc19a858f0a9bf4bd50b0c01043e82acc3d461cfd452c83335e40a1ddf040685bb4fcde1dfb0f4382a9c3d4e0a4d0f0a82b243f8216f4fa42c21f41566c4850f51a2965e40a531ee242c21f415668f050f898224dfe0a1edf0f76830043c2a1f334b8285c5c129a154d0efd8783439ea6ff4ff82c3335e40a17df04069593c2ddab9050f5363c163c2a63d359826dc167a8272c104a665c163d921ea70ad38769c6af61dfb04038281c40f6178704438761c2f622db30fd46cc1610fabf913960afe4573b23eef342999ed43d0e1f930efd95ab42e3ab9c0e682c5d446ce18d05840a83154f8360ac8ea82c77ed01219505860085c1c3d4e0a7105e082933f20b0a153a3f6e4163bf6d9058bd387d3496bde9058400b0f0464f639f8c482c7a25b6b1f1058b648c07466820a630e94856ec17ba09510545a8f04cbd5de05e1e0859642ef1ee0584f1831b35c0b34ad0fa38331c158e1dfb04038281c2f0e08870ec3883030c0b177726f88eeecac9dda05843e87ff43bee17df6502c2b15a6b18a058bcebe013e40b0ccd6f186c8161916098b05c582a2c2b16178b49dc608162fce16c70600821f43df27b1f04fc6b0161916098b05c582a2c2b16178b0add85dec1276c838e202c546c6de6171afc02e3905447282396f7c8fbcc603a1fbd0bde828f464f6c1f948fca296503f2d1f90fdca8fe4158a0aa37bfc85c44fe36161305b1a8263eff3af190b88a9fe43e1e091f41fc69fe61802087d71fca0fe43f6a087505cf87e7c15dacbf98b268569c94be0807054c82b446ce1e3f9d0fc8283b47f317113defa0d6307f3af1972fc8567c2e3e16150b8882a8d6d52664f0b7787d948736b1990557797e62e2216150551ae4242d9225bb171982a2c3a52151b0bf4831758d52a5692986747e78ef2e1f8c8fcce06c9635e1f98aa7a87e613bac598e0fcd8afcae8d81f98b64878f526f21d28ef7ce30e514b2a6f94b7cb1de42cae094f055b85fdd4ef196f98fdc82b15e5f1a6f98600821f43f6a0875063a8575c2aee091f0b2f82e7dbef21e2ef97cf4be43caed0f8e97cc300410fa94f90bcc87e6410b2168f0b8882a8c2c2a16d10b7c9b944198e1f3504038221c7bb194f9ffbc9fc6c4036d3790f098584c136e08e3647c87ef413ba8778e47cc776d90320a8b05d189be3a1f30b2f0517822bc2d6e080f69bca4ce3fef397790447a29e3bef30cc50b6887bb5aef21711055185934db1efbb8ebbcf1de4199d9779d3bc8215d14f1a7798662b75e38ef326bb52cc61de62f7a609b0f0582dec11f61e8b0bc585aec3c561ee375ccb6563a6f399d9185d64de62d9209c90434992fda4d183798eed9ab754031bd7985f4b0ee3baf30801453c826642b321d9905878763c3f1e0a4f0547ba9e532f21fb93fa385a649606165d781c665e617eefe410bbc87e843baa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d58f6485a542e6a08b5706a82ca410d216550fb4833a4101e76f34ef285db42d1de0d5cb32875b416da176d04c785a3daaaa1dc56a4a829542a1e8b550efd87a1c2e2e0cc905648283c2c121525061c855542e661e350b298546c72a217a4c5aac7b24156617870f2385a5c3f5214f30e988283c3e7a0c390aaa878643c6a16090a8da35561516f5558675877adb6e1d5558f648783d938a1dfb0bc3a82543f52150f0e988283c18e2b3150f838203c2ff6745b0b438282322ab17190476b91c470b60c8b04c582e2c1516158b0bc5856ec2ef6093b7b2ac584c3c26335b05076595612aa09350a9a82c442e62bb95041a8907410560c2b0515858ac3c560a8b0f458562c3b16178b0ed5859ac3dd615bb05b582fac13160aeb0b1d829ac11f6af95642a877157e2a16c50a87be15508ab0c3905077e156100208f92e3e826949c561e217d42721563d921e0f64e2adc543bf615f90bc3b4a543f521cf3056a821cc2a1e0a0f061c88c7b5f2b1ec90594bdc543c1eb71504078334459e20a710eb68f71c2dda098eddcac7b25232aa5950594bdc543c1e8d95040787a543c6a93958a8d8746c16360a8b0f458562c1916086b0675879ac13d617ab5b8a6365619a22cf105388f7643ada16ed38af696563d9296650eb682db4131ed19564e2877ec2f0e1fa90e9883064780e0c70e8caefc55432991958fb6b2c553fb1a1958f64a59943ada0b6d04c7a0a54164a17250429854cda52a1dfb0b8387a1c18e20cc9040c8bd043f0e08470bfd8201c164e0ae70fb3827542bda080d0e9e83273a52b1ec9055985e1c2d2e4a6b0fd460a563d920a2736f58589bb92b0ce50bb28783c2a1e0b117b8ab5255692b09355f8a752563d920ab3504a877ec3d0e0a270664832243f521f87052385fec3c0e09270acb859942a660cd320df85c93412b1ec90bc38789d694a1fa8df8ac7b2415aaadc10fd48214c2f0e7b1b0b927dc5610128d04db8ac20042cb21779385e853e413020b410ea0ae854120a1ec5061c877e3562ba4310a8772c563eda327b5db87cc562da21f04d98ac5554187238ecc98ac59643d2a1624d18ac3334d3d6080f053187a54142667351a0e878d35a2b0ac5570273456b0361e12c68aca1b42dca8c09049da545672aa2d3af28ac7c2c19a608b2e28ac21f415661dfd05fe85ff42d461ea304d18568c146e16370b7b87e3c193e1cfd0f7e8ed4d1a3181158be08c1b3fc2b9615770a85ef47cb6d614f70ac776c59a60a8b0ebd85becac3e0872eb0ae98542d919615863182774a489a6158fde85ef42bba226cfd0acfb04d681ba158b2c87f13b42b291d0557668562bba225af50ad58fc1801aa158aaa9cc33942b1ed304c4833242d3a5ec10f43648562d9217e9046a82ef43bba0872fe0ac76757fb1bc158f6487435982aa815560ac32a54949cc158f64822a54949f415f10c82003682b0c010bf38305c3bf61e070f538581c567a0a4cdc0ac76547665d8158b64b75941392f104d40ac7b242d32eb250594821a53bcacfe5452c8785410fa63d357f285954198a0cd14372b2f935fcb08af59dc73f96199a84397902a8f943c2a63d363f283315f7c9c7e58457a836503c1fbe5843e8595419a2c5e50b7685f7d97cb3ec15fc8ae764cf6a160d2ecd8560c1005a3e58f0a8777c2e5e16ed0662833458bc99de58b6485fe47de6301d61e0874a5880af3650f0ab759514b2a9e4e2f2c29c4110e08070ac382b2419921e8959ec6a7961802087d0af1a3b943f6a0c75057ea7914173edb6505688269c2ff60c670b0b874b42a5a1fdd0eb163b9795ca1fb90562a1b946bc2c6e576229e1fb8dcb0ad13b0061b9610fa0ab304498324c3dbe0ad10f76a739395cb087d0559add9415a21eed647287c4c11260c93054982f3dd1caf4e54e72ddbcd67b226c10ff887835aa09f4e58b5a854d42e66a431043782a5c183e1e07061c82e1dbc0a797b06777a39619ca17654de8723961802cdc5520882b24199217b10ff885a84128215fb0b03877ec3c0e1ea7060b8fb04129a3d4122609cd7b6ecb1edf056798f4c7d8264ff39a9855bcdf968b650af776d961802087d0fda821d53c8a0a4cc5b2c7a54af69f3658600821f42f321f99062c8213c3c9e1e156ab285a3dbacbf20505318cd043dbaa2390add876ed0c8a0bbceab2c7bb415a2d9650bfb82b1414e21cf92d288221bb2cb1ec97238b799414e276f30b838321cdea61f690efd8281c3c1e1697065387a5419ca4760ef32c20042a6aa43105078543c523a17550bb2830e51d4996658600821f5494a1e410bcc87e6418b20c57045b87c3c2f1e084f0f2782e042dfa1699563285a3cf3d616ed0f0abf197294a080d0b7ab64143bf60aa6d632c33343ddabfa56a32878559949d4658f6487855b0ca17f70562873e43e8edd85056376197c8e27353250f8543c131e17656ad2856ec15161d9b04ad82d34141e16e3061ca0e937f4b1e1566528fbcc603ac3c14522b6694131e0aa30bfbb91c5734ad5a50add876ec15161e8b0ecd8256c2a561cfb05a6bf6942a6aa43105078543c2dc60c390bb2a0e96872ae904fed2c31c414e21ed105c893d3418c60b9504ee91fd4d6020bf2ead2c784c3f461e130b098318c19c61f63190e6e697a94a16c8ecd2e5294101ae1a50bfb82b1439f20a710fa3878b43bf64b5ef0d2c2005c8e2faa50a9aa90c4141e150f148e85d94187215554752c56edd20a36ed0bbc878d4151616210ffc875ac1089faa58538878b4141e4b5f148e877ec2b760a870f4382a2c15920cc91c5c833ac3bd60a090b048543c3b8a1765061c85555b6e1cca5840783315148a3dd8da52c322414c9d4a5fb2297803294b080d41c282933494b0c010f64bac9418821e9104c8876442c6e1d370b4cb7c943dda17b10b838221c3bf608070bf38569c7d82b705043e77c963baef20505eb85bb42f6217070443877ec100e1e670bf38569cac9e087d0406829342cda1e831aa87ac9618021ec964928590416e2177104d4856a42dee1df70b4c85d243d0e) (ReplayFast.packedGroup 6 0xc9ce4c6ec815cd1a47f50434a0e152cca1e4d0551ab433831bda8d0439875ec151615bb0f098584c3b460b637d4682ef4147aa68d0fcfb9a37ab4aad50d346c33b418da288b05267ea362dba1eed614676a37f91a0a8b0add8784c2c261da306718782c3f3e0bbd0b6e833b5851b0a4d102d824b3f91b16c904158326c3b36095b061d875ec2df60b4d4c46b22343f3e163d06719b99c177a15ad0aee8750c434d988d8ecebbf64fe362dece446c33b4149a94a504d38769c10d217fb05038e96c18ce1d8705de8e71c2dba152cf786c7b24199a843967faab015bc621edd6c0abf054177a1e2f7286828f5bb8aad0d046282a8c3c9a1ea70ad3a0e143bf608070594859543a4e0ce70b4b8229c193a380904da8234c13a9ad0d86678e16d48e18d0d8e9e8234c1939b50d85c4a10341622e50d8f64b78352cca0b290b94822a419520869064ca77941802087d7086aa0543f6a08754a06784361802087d0bcc82164101e0cc546ca77836100216c90b3885cdc10ee1e77047b82bdc13ee0b010fe485a65f41ae0d94d067e83614c69ff5706c82ddb341b0b772824941b45f4217a30431856ec11fad40d228482a2c3ec60bbd0aa5821ac3ad6095b0f66857e42b5a17ad0ba1b9fa41861d40d8b1e91423281b9e450f178331419a2c384c206c7b24172e1f290588a5993301b0c994ef27a0362d92bd790e9472037e82a08f8c406c3004159237bb0f438761c39ea1dfb0503857ec3b4e09410506825333feb1f2d33467bfd63f7aaa710bde73fd72fea241cc7fac27742bbab7f58439823543a5197f58415828ac3c560a8b0ac585e2c2b76163b047dbced3d7eb0c0119f8821f397eb09590fd185de4182615850a8264fd611c6178505c2823f412b215051bfc85de3bbeb16c90aaa830e5f16ad1f505458322c3ad60ceb0ef5875edeaaa16c57c2a85eac2b160b1b0f1a87654172a1d29043987ba415c61e44e8fac76ac2a3615bb5a5a85de383eb1da30609607d7ddea176d450282c454eeabc14f77ae465539eaa6f57d7a82db43ebe17df062e82c456c21a6f5cd7a85f7c16dafaf5c50282c45b5eb165d540a66bd6162282f50b2eaf0543ada0b6d0fafa904414e2c6e50f2e823454b8982f5c50282db42a5eb3150ad7673d7e9ea1edf55ba82c443cbacd90fa7ac21f415660aed4fba87c4c1126c7755fba85fe42da20b11476c87974e8b629610f838221c2ff608070ea382f1c112ebdd90b99822d44e7dbf758457acc5410dd9f758588b5dd3deeb1659598a9cc343bf20b5543f4821cbaeeb42bf7d0a65dd63d2a9395398669dd62b3aa238e3bac7b1c138e1dfb040385c1c3ff648ad18c06add6125eb31504d762dd63aaa730cf9bac334459e20a70e9bac300410fa1e410bcc87e6410b20c590b9b85c3c191e0b8f04278593c3c9e0b810f2eb55d7766a169972bae45d43aca0ce50bb28783c2a1e0b117b8aad255412a1dfb0f4385c5c1992717b4a5a645d63d92173105c4878556d6a89b504c7bded41622c6750594821a55b6a080f658aa77942eda168f43b8b1b938ceba475753a85a3c2eda9665240d9cfabd4eb1ec90576b4ed5052a080f0507b2ad412aafc754522b27152e6a0c70fe3ac7715692a17250a878214c1872d2950efd87a1d156a0cc90ed5858251aa9a4758b4a822d4126abfb5658aa59942dda176d0b47b55543b8a0a55403a877ec3d0e171705648549419658075d04aa2d542a1dbfb58407a29151f6a168f0bb6a7f652cc98fb585768b763ef6b0835120e820ac1456162b05458562c3b161dab0b3587bac2b76098b0575829ad276a84b4f9dac5db59a2a317ee9dafdcd5e62993b58f6482ca55b6a080f19a0adc542d1e1e0f056882024ede5adb58559833454e6a1655059a87c143b8e0bc70efd85fec3a4e09870f8b822cc2e160b1106648219413a989b585b6ac8157d6a241d0415828ac3c560a8b0ac585e2df871beb58f6482c4576e296650594821a51b2a9de504076dad62a6a173506628283c101ecab504c782db42dc6317f0588b2c550daa9664e55aee2d509698ab58f438289c2e2ec9c5066485c943b8a16090429a52d42a1e1555061cbd5542ef20a8b0a8d856ed696b1e3505caa78d3296b1ec90559b9454191258acc25ac2c44943df8b5861ca1753716b9f35041a8907410560a2b0b1582a2c2b161d8b0ed5859ac3dd6098b0575829ad6e2a0b117b8a8783b3e6b0b11658aa1b535e6b179d4f38b84d5d669f7358f648771d338297358efd874c49b19a7358b2aa43843b8e740b05e36ecd63c2a16996e4ab38d3d66ba5350400a4cd45a765409047c87964a845933586458262c17160a8b0ac585e2c2a3614fb0bbd824ec3c6a1f5504398277418c60c1305f98238cc111a53585caa78d42ef254090b1c8262c1716158b0bc585dec12760873047e82b8c3f469670f09ac76ac3f560a8b0ec58322c105617cb6b38678d612b21e051d0e8304b9c6b0b894b2a82c4522aa90350a8c85f54106a241d0415830ac1456162b0f1582a2c3d16158b0ec585e2c3b56166b0f75856ec3a960b6b04c582bac2c760a6b047db50d5ee2a1e0f5b8a8203c198aaf94ea1ae20d43b8ab71564e2857e43bf6a0950a878283c18723a11047cbd054108988358f07b52542a1e845542ea640d7232ac4d5436aa59943ada0b6d0bb68263c2d1eebd5414ab55542e4a0b250e99826d42e4e08a70653877ec100e0a070bc38561c190e45eaf5eac5b243d920cc505078203da3aa1dfb0bc3a82543f52150f0b74acc541872155542ea874a43b2a1e350a8d82c6c1516158b0645833ac3bd617ab58ea6175610560c2b051582a2c3d16158b0ed582fac13160aeb58eac5b15f0a9d1d58f43b271419921dc56a4a858242a1e0c390aaabd55415161dab0a8d85de43c6a095905ca87fe43b2a1e051d0ea0dc30dab1ec90594821a5ee2a1e0f6e6a83314141e080f598aaac5365ab08010ebd85dec99ee0a8b0ac582fc43b56098b2ef5773571b2a080f4ef285db42d1ec6e50b838321c3bf60a070b4b8329c7811)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e070eed828ac2bf6178705c3bbfd5125a43bf0f6fb076419de9f6d060f607b61802a47143f882f0c10461623061d858ecba761e5d333782a2c2b160a3d267f85c5c192e0a970eed828ac3bf60a070f03bbfd43b4e0b870f6f82b25f04a1eed0fe08553385db1fa12abd87ee548e20bc30f2e97d1bd9db0b1140766b3b7fc82c4ed6a76bd3b67de68439453c753b62cbac5cd643c83335ca19c4ededb68a9ed7f71f8ed8b0a82a8d91da558d062e8fbbb51db1d116476c74350b5988ed8f4c8215c3e6e0b0f04478763c3f1e0a4f7fb6603b63c2aa36cffb6c78543cba905151b667db61876163b05458562c2cd6151b063585deddee9976dc916b25c4857ee810e3b6c5c5deb8a0c96fdb6c776d42da8438edb6f14b55a5a286cf5b6c5acc11aa550ce5b6c5b243c6a08250fe28764c3be2b7f4f1b6c5e751a29a36d8f2e9b4ac9cfd836d8b35a75b43cd5bd6d8f75827ad3adb0a8b0f45830ec3af61dbb1fa97d5b61456bb59180e755b62a9a094d0a7aae8b34adb0c5d49749593b0adb179d78b8bc4b42b160a2b048d8276c2ef6f92d6136b6ab52e59d16de0b6878d474da9774d0b6cc9c450d9c16d85aab39b41046162314368c8741876721d6b66739b7272ac72d4e367d9b62dcaaf34db36c238c2c72c80d0f22799b63eaada6cd336c5ad43d6a2960c336c5e75f4db093b4a8a9af1bb4db16596396acb5410e60c6304ee8764cf58a93f50609649b63d2aef750f1ab09b62d92f92d0ede8542c2fd20cd4ce36c2d5528da0a8b0435875ec10e6ef756a16b5b3328db0c4b0ed587badc65aa810c236c7ecc2fae1f770ac78217c187e1ecf0ba2a81b47d82081704038211c3cba6d7ed036f6eb43ada0b6d0bb68277c11be0c010f2e85a65325ae92d5208b3715101a0ad10f53833243fe217b10efd85a84dfe9dbadd5d6824643cba567ed5d6c9c843bb60bdb0bed82a2c3d16158b0645821ac19d60c3b0f35827ac2f56286d0f2e9f7ec16de0ce562d6874bd2f72cd91046f8bab413bdc5ad8f4aadc530b5b1fb90b0a82a8dd35af42cccd6c298cfd4de9ad8f64825743fae08f70ec787c7c18be163f0654831758d59c1ad843ea28b4100615310ff385fed5e99eead843e8578d2c4a0802c756e5fa4bdd208630bd18776c99e20a8b471671ab61712dcad4d5687514175ddaad85aa978ab355b1731056285a65415a1d6d0b7687bb5924a15df066f90fc4cd1a08630531b3564175ddcad848c854643a3217d5041a858d4483a082b0615828ac3c560ac5054587a2c2b16178b0add87bec2c7608fb5056875b42dda1eed0aef8337d159a3dc6d056c300410fa30211690825042bf61dfb0fa387a9d938a38410f7c825343b86ebf4cb96c2c65e25a32ad0ede71cb61876163b0f1d824ec1516158b0ec585e2c3b56166b0f75831ac2dd60b8b5b8a78cb7865a1778d196f2fd411f9c32d8400831e4124209390b70823f41682a2ccd696c30ec2c76093b05458562c2f16174b051582e2cd2d5c52dd238ab01470b5f92dc7fa85b23725b15430f71764b6b8de08fccc96e5c15d25b094d1ea0ae8b3925b8d157c02624b6102a47baf896c262d44e1b12da079874c42a62228d59ec9dbcb825b17070f438c604196a0cc8ef16c33151f699e2dd98ab77d3dc5b0ccd6ff89fa9b9c5b663b7a16638b62d92e2690b64820ac3af616fb1d2d874a5839a0872fd16e04541281ba2d843e83034141a080345168ecb42fcd8a2d8600821f439ea14f519b8648b62b4e4a5f040382a64110ec6e4fe16c7a9c174e1dfb0f03857ec2fce16c774b8630b6110eea14fa16c2a8d8599b42d8eeeb2d63a85b3c3704b5650b62d661ddd0431908043f7a4b374ffa8776c17b60a8b0f458766c18760c5b0ba6823f43c061fccf016dfc6c3dba758d135d8776c17b68379054587a2c1056172b0ecd85d6c18761d7b0b7d8252c18b60cdb0e7da6f343de21775111c66f36100216c904c0a773410e68fe96934874a411aa1e0960e687fa411fa17d105018780d49999dcd843192cdc11fab8cd0f0185e54172a6fcceae6c776d139a0a8b0b1e930038b9b1ec9649282ca410d2980cece6c937c6ee214f504fc96d942a9989cd8eed98c3415161de305018766c169a304ee0e6c2354ac7581cd8ebd823ec1516178b0f2585d2c3bb61e2b0bde87ef42bbae80ceb66c27743b26cb58f366c546c3e360a8b0bc5820ec4b75bacd8f5382e9c3bf61e070afda0813959b273b0b6462b36d5da1de304318defc10e6163d2b1d68b3617261624e166c2b1418ba3eef2ac6b19c3b99b16c90f6b879dc3a51accd8abbb1333999b0c010f64823c42cba17b70b4cb2853c99b15fd6c66693362e9a1fcce266c575c2cbeef4d06676e33613ba3e26ec66c300410fa0875063a829d42bae165f04af85d7c15fafd4cf066c907414561e2b0ac585e2c2c7608fb19ad826dbde9b1d117da66bd362bc60967048b91adbee9b15bb7d1c8584dab4a609b05bd87a2c3db65c66fda6c300410fa15b50fda821d418ea0a750f6b879dc111e095f0baf82bf42bfafd4d0ea287abbfa9b1e150b2e85a641566894d0eb682db42eda1f9f05cf82935294a1ea704d382b443bf617fb067385a5c18ce8d0d0a7987f742a59894dcdc682f0ce6a609ef5426a71343f3e964d0666942f5f0a20a030ef18776c645e0a8b0b1e82d54187616fb229d65936173e1ec90559879343d4e09a70ed3a0e143bf617fb050385a5cfc8e0c670e8b8761c192e380905648e71c196608e9052985fcc2e599c4d8f2687a9c3b4e1dfb05038799c19ce1e170b4b8761c192e8d0d1c048332411661f1d0af185bb5dc09a84d8bea828d4483a0c2b051587a2c2b160beb0b1d8a1b4199e0ac50f2687a9c3b4e0ba70efd8281c3c0e16970ec38325c2d8e38090664822cc3df216090b29820e42f499b8df78682e7d3b1a241d18bf820ac14561e2b05458562c2f1615bb0b1d823ec3c26335b0f57676375b1a3ef356a86b6361566c18d0e79827743f7a0bbd0ece828f5931a1f9f0676829343d4e1dfb067385a5cef22) (ReplayFast.packedGroup 6 0x166ece3ec3395deeaa87cd63ec5cc42d92f07d660a85a652f72286d0517830edeada0a8b0e948546c968e8b75521885bbb50fb1ec55d0a721f7a23a9c5cc43ec5c442a9df07d843e82acc3bfa0bfd0bfe85a8c3d4609a30ad185dcc3ee60a370b1b82bdc2dee1f8f064f8797c3fbe093f0e7e87bf5677a1d6d05b685db476a61ddf056f855142e8a3dbd0b888573b677b3d6d415e8743413a6c5bd450282f0d8a2a0ccd56de85c45c6da15ced6dee36f42c2af5bcc6dec5e758eb9f5bd8fdcabb74158ac0dd0aceaa3743bbdc5bd8f0a879742e62c5150b4c82c45b5ea0ccd05e1bfaf43f720ac56502884243bbe668d0f7cacb7487e1febd8ae7b1d75f6da286d0b119306df0a20c3b0b1d85cbc1516158b05318216c2b7614fb0bcd8284c2e9a17af755ece875685a1ddd24d462af768724df0f95ee28c43d6aa430e95ec7ee5b6d992bd846aa48542eaa1ee3191760af6123215190e8c85f54106a94bd04eb825dc3c3e0c5f0f2f8757dd9d994bdda9e87ee5c17ab73d043b8907410560a2b0f1582a2c2b16178b0add858ec11f6286d485ef10e4155de0bd847b8907410560a2b0f1582a2c2b16178b0add858ec11f6286d621c82ebb6e7b9b3d0e9b827dc3bee241d05158562c2c76286d67faab4f3367bcd3d120e820ac14561e2b05458562c2f1615bb0b1d823ec50dacff518bf8784d887215577066ab4f62cbaf6d8e69ec59c4172e0af776766d4f7b27a167105cb821dc11ee0af704fb832dc142af42cec9ec7b24483a082b0615828ac3c560a8b0f458562c2f1615bb0f7d858ec11f68a3d056b829dc153e159f045487d3c142a0ac50e88be8f4178676bb0f2ea2b35b53a171efd1ef3fd47b8e301d0e8f85c7c145e86716f16628f7447a0c370e7b820fc3c7ea8ed04e7688f63a1a0b11060087b243c2ae43d4c1e82dc42ee216f7055b82d2415460ac50f2e991fbc87b1d3705e782a8c3cba793b6d02a2b359fe9983d860087b25c07a1e9104c8858dc3b021f29406e8595bc07befdd67faa2b3417861e5d51b68573d940a1ddef7eee29642cbac8ed7b6c63f77afba179d5beec2c45f699d7dd8588b1d743f7216150e86aef75140aacccddeec300410fa0bc3576e87ed410ea165f04af85d7c2f021f81057e857f4158aaccd062e87b243c9a1ea704d38569c3b4e0ba70efd85fec100e0a070f0385e1c168e16970ea38221c192e16c711de8e024695a1ef90659b80b4de760b9f0f7698d7c18e21fd9040c828643c4a08532aad85ee35dbb1ec96e6e87975cdba083f0f1f832a53559e6ddde6e83335285ae2dd7c7682b142d32ca051ad88777cc8121ef92346acb763bb608390545b4ea3c5bb087d055987c4c11260c93760e6f376f276ce2cee6ec21f41566e02d452ca16b43e2608930eb987b7c47fe0ac50f76ab9a42e2e08970efd8201c2bf6178746166a3762dda564f0f538569c94be1dfb040382a659a0ab1c4e06ec7cb51d5980dd8f2ebfd76158a169905d8ad0e42e0e1f0704438d20415921dfb0bfd8201c2d0e0897708871d7618021ec97d2e82f0d34bac92d0e868a1b410461623061d858ecba760a8b0ac5828f42cd6151b0eed828ac18d6177b0b2ebbfd514b2f95d68ae8310417521d370f0a93f6c968eb15d67007e57618021ec90b20856a43beea2c10f0a944ed999ab15d8672bbdd3a2bb0c01043eb05743f6ae4cce0aec21f415661e15672e87c4c11260c930eb9a0fb39cbb1ec90559bfdb419ba1699650a9ee1c9fb6508743ce85fbbf4bb1d0d4502b297534bb165705e78333dfc39ca5d8f64bf90589dae25d0f94879752cc9e25d8f64bf1742e521e5d75927f1763d921e5d560aab3b338bb1ec9055985ea415ae0a77048f82a7c2b3e08a90b54855cd3b3a1f4f64968785416221d0d0f2ebc17417869b9d7f627c1763a1a1e5d7dce8747db73aa4a5143685a641876163b2e9d93f6c1516158b051ea0db42a360c6b0bbd98da4ec0e4b470b77a1e76df96ef74fdcec7b75f6da1fbcedcefae75373bc4ed7f207ae7650da7b41061d858ecba76343305458562ceb821e4b0ba58776c1456177b2d33ba0333b3b1fb90b0a8743415461711674ea281418bae02d0e8f9fc6dcd9a0ac50f76a0675cd3a094d0b8f8c2ec17b6d5cd0f458277439f68b590517878342c1ad9ccc0ced993d759afc2d055785bbc145eaa150b3773a763cba969d3f8da88e5b42a8a78cb4ee9a74ed75e69d8676b55b34d3b0ccd4a16a6a75f53b0ac50b4cb6a762ddaa0accd4ec5c7cbdd299ad66ac82abb153b0c01043e879042f321f99042c8316418ae08b70f8785e3c109e1e4f05c082c45ba3a1d0d0562adc75140a0bc3057c87d1c198e1dfb040385e1c2d2e0887045388ef413a616151c04831743d92e02d0b4787bb47bb2c6e506388203c3f520a190e98a0664136a098f0b4abf8536e3b0a150b4c873e43e8e0cc70563877ec100e0a070bc38221c3b0eb31d052e88303163b0aa30f2eab453663b1eed0b7685a3cf3d6098f2f74a50b5335acd590507774762fee16990f0ab4dd417861e5d4a8ead4762ecad51db9a98543b2a3b16c90f2eb95d450da0c3b0b1d974ec1516158b0a8d8776c1456177b0fdeadfa53429d11d8aa2875142e8a0a0f05c4874353c39fe1d8ae782adc139eff6ccf0ec2c442aae1e15530ea5875ac3a086f6d0e758762cbeca1ccb0ec7b242b52ca1cd30ec29dc123e159f0f0a82abdb43bca1d041f9e6ddd35a09cee50ec785410deaccd060087b25383a0b710bb885bdc156e16990f2ead0e416919c1d8bd7bfdb3d83b09d30f0ab0bb507da0bcf0e868797415461f33267f85c5c192e0a970efd8281c3c0e15fb0bc38769c170e892d21df82b2419de0c1f0a7882d950fdab7ed0bde87ef42bba09dd0f6eb2b343dbe65870bef6dfb63bb60a8b0b7db6814f276561f771661fb7e9da17bd0fdeb53b52bd2439b05458546c2b7616130f05821cc3dbaa7397ba6a2dd5039983ed8fdca07b43a1aaced0f2e82f0c50da1d7904118588c3e664cff061d858ec2e2e0a9705458562c3bf6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97238e7a82004180216c9043e82acc16221e156f4187c4c112609f70eafbb88dc38a1d2904a0820ac14560a210a98828341516158b04a6876ac13160bc3055182604179e5c7d041c8e7d3ca47087d0559878541622a9230aa687c4c1126ee22f491c785552470b116f417248e1622de8305e782a8cf275d123db36a8cb32247080d043e82acd6c461f13044982c443c2a0a4d7711c769d245a0a070b5a8325c2e65b623f83ea688c915a15fb0b03877ec3c0e1ea7060b8fb0418999a23f83ea8db4196a976ce511c300410fa15b50fda821d418ea1ed70f3b8223c2c3e0a5f05afbb08c1632b7dcf611fa60d1fba1d6d05b685db43f3e0b9f5beea108c2dcaf82306676108f3046f8238b8882a8c158acbf8cc11c333dba060c5d0bcea19b5c26a9e7178b8bc4b42b160a2b0e958286c16361ebb0bbdb2f0c2f0e1f870efd85fec3d4e086704b39f1ada9861fa1051e823e429f21dbd706185b743c5e16d10a9672f0e3d92c1c35ae187ea42dd21d316e66857742de21dbd051e829b43cce1dfb0433854b4172216d15c0a878bb6b87f07d0568854b410ce0c670b33877ec2ff61e070f638269c2f8e7c6b0f5787e85fa0614f90f1782964198a1655139f7070e2d9216dd0ede828f5958608690e94824f42fd215e90439878d4172a15950f1783314c6be1fa1047c853e41292f0c30ae592b0d5185cac38f6482acc197a1fa90e98829b43cce1dfb0f538219c13ce7c6b061e87e84101608f90a7c874b5c18616d10f177530e14da0c6d0b5882d8d83ea1d2cc261c2c443c2a8e82dc61fc1f42cbe0cdf4bdc82cbb51870801051c858e5b259f0c38fcabadb42be6b92d4b387830fecda095942b6823f43c6a15430f028304b3e870c01043e879043d3217990fcc8216418b21f97062b85cdc116e170f064785e3c3c9e0b810b7ebfe0c2fee1e150e86b4dd41786286d061d828ec2c761e3b054587a2c2b161d8b0b3587bac2a361ddb0add82dac14560c6b0bbd85bad04861d6d05b685db43fc617e304c785a3d1c861e5d058885a65fc86080f0662a810dbc5a165545227f90fbc86ae430f077790fdeea16590f4aa7a0b5c87f07d7b8a9287b1c87f07d0eea87f5419ca17650abc879e43cba1e0f0a8782c442d32f7155a4aa82543bf60a0f0b8387914188a1ed10afc85ec417221704c121fc1f5153a159d058885a656a3a0b110b4ca610df306a443783e92d1ddeead51cd221fc1f4199aa3152cb58783dee2afc64cc21fc1f4101e0cc578219a7ac2d1df0438f6485b447bb28a4505948b3c340871ec969da82ca5e6e9ff838b0aa4e0c101e08c50b88873e43e8e08c70663877ec2ff60807050785e1c178e088711de9457c2d1e176d05c4a2c742dda098f2cb59e7adcefa668cc9c1c7b242e220ac50e7c87d1c198e1dfb040385e1c110e23bd42c1875b416da176d06388263c2d1e1d31637287ea30b078b1d7cc1c5bb43dda098f4cd685a3bd3071d450ba28283da3060c77688e6c60e18baeefce8c1c555dc3059183f83eaa3b3c307887d0f0a821bc3d5ede835b7e8273bbd07f07d51b667a0e3d8acb6cf741c7a55272ae66d0f1a63a0e3d921d0d7d01b980d2c061d6d05b685db411dac0830b38856a43b2e1f37063b82adc2eee1d770ba2be20d4506a2c0f141c20350d21a283f83eaa20d1106f07d0b7285e75c2e2f1717d368a1b5e25a158b0515831ac12360b1b0bbda49b54ada1db6fc41fc1f47d8217e70efd87a1c9be1a883f83ebf40d11074df1289d9316cdda61e950b2cb45b42f6dc0838f6482acde0faa36d0fae8237415ba167304b98577c19bec76d5208ad40c156a16b50662bb40dcd3a08b30f538269c3bf617fb0f0b8319dc606b1c5103d873d42a59e303843e8578de0fa16c304f17f40e2dcaf66d6e81c5e75f4da286cf681fc1f43a461f237756856358359b5038600bc1f5bc061d230f918fb042fce1fe7060b877ec2ff61e0704338259c2c0ec1030b6882345dd5a09410ac6a07138207f07d0fd8854b42a628a2cef01fc1f5cd3a1ea70efd857ed6c058e0386009706cd2bdb603860085a646ec19603effea180bcc07f07d04ae853dd08d98603c476a680bf407f07d04bb8317d46d99a038f64bc1f5640615a926f8923a553f9b2038f64bc1f546da1fd7047b87c7c195209cf05c485d142e62c92505e18a1b42d320c3b0b1d878ec1516158b0ec5859ac3dd6151b0eed831ac2ef616eb6dbe8577d7ffa0ccd4bdc87bb59b8a7487059782b243d2a14f14e3e6fff6e51a0cdeeffec7b25e0fa1545055a85ad553faa36d04ae87f5c11ee1d8f0f8f8317c195209cf05c4b1d742e62c92505e18a1b42c460cc5061d858ec165e0baf05458562d7ada085b0add853ec2f36d5fd066fa66b414c6174d755e8284babfbf07d066687bb59b8ac76d0564832ccf70e14f10b49833952629a9fd8f64821f41566f07d0ad4937c43d0e0b870efd8781c2fce1697054b8fb04c8f652fef77ec7b243f72b6fd04d482b1515f9b6fdd57e8245411ae087705878787c113e09d34d7e82e2525f99afd8bb6babf6154676bad57ec7435e0fa85acc57ec7b25e0fa15a9455e82adb25fb1ec9055985ea4112a0c95056b829dc123e159f04548785590fa159d487e82f0dfcfaa7b9055187d3d48e21d9d660a8e16c1916098b05c582a2c2b16178b0add85dec127690bcc87eef9f4199afe7d4e2e876741622ab7d0517a9df43e9e1731660a82abd02fa171f334697ba5cefb086366ac69df7f6daf8510b4c833142e3edb7d8b768b484101ab024d5bec2005e0fa99ad053185c7d02fa1f4f1669b4af56a1a0823143687b7418760a3b0b1d824ec177a0a8b0f458562c2f16f2bd042d856ec17d61edb0b5d829ec2f36177b05c585bbc14265c670ba685d943c1692bd3bcc8554c93660980c0befc1f5f539fe7d8ea282abb7cfb1d1f0e86b39f43e9e1f113b5d739f62e8a0b11563e85cc5e0facc150f7685a652f72cdc5143682b24145e0c3b0b1d878ec29e2836d5eb6876541516158b0ec58546c18d6177b0b75a71f4d70e) (ReplayFast.packedGroup 5 0x1f0f048f8267c2b3e171158c17a84fe0faefe3048a8235c15ae0877053b82c3c3e1e091f044f8267c2b3e15190b8c85f54106a0a35120ea0af410560c2b051582db42eda0a8b0f458562c3a3e1e5d0ed5859ac2b761d4b05b5858ec162297b9051782abd8026eafd0fa77004fdfc608d705878787c133e286d68917bf8e1802087d6f71879043d3217990fcc8216418b21f97062b85cdc116e170f064782e3c2f1e164f0f2782e052b469f43048c854643a3217d5041a8907410560c2b0515878ac15161e8b0ac585e2c2b761efb0b1d823ec3c2a0b11783eaa78c3ada1e5d458e85fdc50dad574d4f1efb8c2feef65505e1879755a2a16ed0f768283c131e168f4566b10e37dc7286d7b2a77b8e18021ec953b182104188208910f488264417520b97042b8335c13ae08370a9b874dc3b021f294ad185cc41622f07d4871a0af4171216990f0a8797561c60bc344718a1b418760a8b0eeda538c3baef85105eb85bb5c50617b0ca71fc1f43dda17b10b8387c1c110e1dfb0bfd8201cf30e16870ac3bc71311c7f07d7fae8595b61c71d0d0f2ea103321c71d6d05b685db417ae1dd7043ebc1f42d321e5d0bd885c1c110e86910efd8201c181a17e70ad3bcd134ec7fb630abb8597d9445fb63f5b18244c2bee163f74917ad8e18021ec905c4b458c16e217710ad48765c3e6e0c770a7b877dd2b46f07d0b4caa58c3ada176d0ebb82c443c2a1e5d05a487a1c3b0e0b870efd8281c3c0e17e70b4b8769c152ef924d4b1e0af43c2a0b110f2ebbbf50985d163843e82acc3c2a9fa30eb9824dc13ee0a4f0f4f8757c147e09fd4ad185cc42d32c66305b685db42fbee5a30f6f7198f057ae2dd0aceba98c179e1d117c317a98e3a1a0b116d7a82f0c50da666f061d85c5c152e0a8b0efd8781c3bb615fb0bc382e1c8f7643bf06778307cdf969f6d0457a3b64198a1edf39dfbe1442fbdf863860082f3c1546666f0b8b8325c152e1dfb05038781c2bf6178705a382b1c170e0cc921df82b243d12fa2ccfd1c5cc5d246095d0feb823dc3b1e1f1f062fa568dab461fb97ad185db416221e5d5c61a130c175e17d5051a8907410560a2b0b1582a2c2b161d8b0ed5859ac3dd6098b0575858ec14d6286d62d6be2d5ff81f5a3c15e879750985d5a3c8c18273b2b47163574c17968e15da0ccd4f5187595924617650672821f4156616990588aa48c3cba089305498b0b4183e16895896b04b42a6a1dfb0f13879933d47a0a305c485a643c2ab6a30489aa48b6d478f23043e82acdc1460b110f2eaa48c3e26089304fb8293c3d3e1d5f70e2bb88dc5460bc30551bf28c179de2a38600b948c129a1cf53dc17f28fe0fa84a30b838221c3bf608070bc38561c112e43bf23dd85ccc183e0cef0b5aa07d30947de2d5336822bc2e66086f0b8b82a5d3c5a1dfb0f038307c2f0e0b8721df7828e147ea922d051c24642a321d196f91828fdd245df23f79187a7dd245ef238b2e87855ee468f23849baa48bee4791234b918293dd245)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xad7043b829dc161e1f0f0f0f8247c113e099f0acf822a54f26e8530fa785c45ddfa159d4ece7a14e17120b110f2e87b241566efe30bd482454112a0c95046b82b5c10ee0a77058787c3c3c3e091f044f8267c2b3e08a95e0a82f0c3c4690fcd3c9fbf8c3ada0b6d0bb685c7c3a3ea6130fa782c441802f07d77f182b5c14ee1f0f048f8567dce260bc342c985d9419ca16ef0b378fb042d321e5d2dbf83024182ecdc50f03833242c0e6b72c2c9f924c18baf07d77f182b5c14ee1f0f048f8567c7d821d23520885f9c102e1dfb04038219c13ce08470f6482acc197aefe30bd482b5c14ee1f0f048f8567c11521e73061eaf24c156af293051785b4454fec1030a98821b56829f293f7f18245411ae087705878787c113e099f7b3682abb7927efe3048a8235c10ee0b0f0f0f8227c133ede2d0557bf40c145de4938b4c829741802f07d77f18245411ae0ad7043b829dc161e1f0f0f0f8247c113e099f0acf8fb059b8a5b7f4bdc8305c19920a2f0f0382abc2c0e9e2d0b77bba0c2d126a250b3779c4fdfc6be13055a85ad4198a0a2f0557a544c10faf07d77f182b5c14ee1f0f048f8567c2eca0ce50b77859bc3cbac76d66e2832cc116616d3062983325745a08030b44ad0532a270a5d783ebbf8c15ae0a77058787c3c3c3e091f04cf8567daada1ea70ed3877ec140e15fb0ec393aec7172166f598a85bbb7c271699783ebbf8c15ae0a770f878247c2b3e1e5d5208a380df6e2d56cd309fbf8c15ae) (ReplayFast.packedGroup 0 0x3bf8dfcfa1e15750985cc43d92f07d77f18245411ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 99, 106, 113, 123, 128, 145, 153, 174, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h86, h97, h99, h106, h113, h123, h128, h145, h153, h174, h193, h201, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem Packed34Bank.L0Proof : Packed34Bank.R2.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b49 b53 b56 b61 b64 b72 b76 b87 b96 b100 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6e).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H2 := by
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
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x46e).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3538153a029d0e4e064ec0938313a089d004e0f8ee0f1c1b1d058e80c7074761ffc0ffd0bfe81ff06ff782ff00ff4323a091c011d8787038740c3a1a1c0a1dc0438383a0c1d0c0e0efec1bf8003a1fec0fedf03f60df682fb407d83bdb06f602f6867b413d80bfb867f007b43dda0eec06ed86bb02bb439da09fc08ede00ec1f6d07b681db06db6036c01fd0cb6825b079b707360336869b414d804db0e360636811b07bf7e186c086d003687eb01eb61bac0bad01d6876b036b7077e02d6866b41358035b03560d5682ab40558395bc1958095a18ad037e0456c01583e5a0f2d03960d96e0b2c032d0e96834b014b6192c092d00960f16f838b018b4345a0a2c022d870b030b435fa0afc042dc3058105a002d0fe607e6c0f98379a0bcd01e60ee6f06e602e6867341398039b0f66076681b343598159b80b303334099a18cc00cd80bf073f419f80e9bf86d302d34069a1d4c0d4d815306534129a014c1e4dc1c980c9a1a4d027e0526c0498389a0c4d02260c26f0426002687e341f180f1b0dc605c680e343b181b1b8163063f4331a08fc00fd87df0263403183d1be0e8c068d0d4682a300a361c8c0c8d0246862302237004607be87c341e180e1b0d86058680c343a181a1bc0ef836fa050d0c860486c02183c1a0e0d03060d06e0a0c1c0d0606810302df6037c1d7d06be0ffafc1fe80fea1bf501fa0efac1be80bea09f500fa0f7ae0ef41af502be873d033d608f400f50cbe87dd03dd7825f065d412ea01741e75819d069d414ea02741c75c18e802fa0475043a0fdac1f680f6a1bb40bb5f0eda06da816d43368136b0f5a075a879f43568156b839f00ad4396a0cb404b5862d022d4016a1f340f35e07341b35059a80cd074d60d340535033e838d018d70d1a051a808d43868186b021a0c1a820d000d7f87f503f540faa1a7c1bd582f500f543baa0dd405d5c33a83daa0a7d076a036ac35a815aa02d50e6a066af026a0c6a823543ea81eab013e03aa86d5416a806ab87550355432aa095401558795039540ca834abe0a5402550e2a831506156085400550fca83e5071f703ca0dca80e543b281b2b0cca00ca87a541d280d2bc3528152a0c7d014a0e4ac08f8192a1895044a004ae187c1f15078a81c506c560b141d15068a0c8afc1228022a087d0f0a070ac0c28342a0a15010a0e0ae0c140415000a87f903f961be40be501f28779037978179001f413ca01e41ee583b901b9415ca02e404e5c31c83eca0f6503b20db2c16c806ca1d640565f0cb204b2805941cc83f7b033207de8699414c804cb87190319408ca18640865801907e941f4a07a41ba5e0ba403a50ed283690169619a409a500d287a903a9703520d5282a940f78377b05de0152832901297f0c520452802943e481e4b01de039282c9406483a4b834901494124a01241e25838901894044a1c241825e0fc41bc505e280f1076f61dc40dc506de81710671704e2006e807143d881d8b03620d62816f066f7c0588398a0cc502620462c3e881e8a1b4505a201a2e1d440d4502a286510251601441e450722819106917826f02914388a0c4401bd811106114108a00441f85c1f080f0a1ebd075e0dc2c1708070a1d840585f866102614030a1e840e8581a106a14150a02841c85c19080d7a00850f820782c35780e0a1b0505820182f0e820682814143c081c0b055e0302868141408040b870103014080a180402bd82fe037e433f013f3e01f81ef9077c81be06be60af802f90e7c872f033e7027c047c87de419781ef30dbc05bc80de43af01af3c0af032f2097900bc0f3cc1cf00cf20a790e3c063ce04781879043c87ee03ee607b81bb905dc01dcff876e036e40b7219b809b9806e012f43d7218bc0ab9c0570197204b9045e045cc01703e720f39039c0d9cf059c019c874e41a700a730c9c049c8237402703c73838e068e4017a02381c39830e010e430701073e00381fd907ec81f606f660bd803d90eec837607cf702ec0cec8276403b03db3076c036c86b6415b005b3c39b019b208d9006c0facc1eb036b21d5906ac02ace1958095900ac87960396606581a59052c022cfc30b010b200590fcc0dccc1e78173203990ecc039ee199809990d9e83a606a660a9802990e4c832601267802602cf4067a1b180b1980c6074641a3205181919c02303c3206190e9e0d0cc043038320d3c1819f040c000c87fa41fd00fd305f401f4877a41bd013d3807a07ba41dd206e80b6980da075a41ad20568053de01681e690c9e824f004f61e3c06690c34821a07ea707d4071e81ea40c7837530d1e02d4826a028f7f011e0f5483aa43550155301540e54832a40950387b862a022a401521f280f2981ca06ca416521d280d29e052819290494804a078a60e2806290d14828a008a7061e0e14830a4085030530414001487f203f27c0f9037920bc901e40ee4c1b900b9219c904e400e4e1ec80ec9036486b202b2602c81cc906648132063278232003243e920f48074986d202d2406921d480d49c0a903292094900a40f24c1c900c921a480249f871203124089218480849801203e240f121b880b89c07103b120d8902c40cc4c03103d120e8903440d44f0544014487224091031130444004487c241e100e1382c2074240a1219080909810f060f41078007be0e0806090d048282008261c080c09020486020202700040ff883fc40fe037e305f801f8877c41be00be3c33e013e21ef103780d78c15e005e21cf106780278e18f008f1007887dc07f760f70077106b802b8ff0cb804b8805c43ce01ce303380d38829c404e038e3831c011c41fba1bb003b1876c026c403621eb00eb1e06b00ab10158812c062c608b000b10f9883cc01cc70d980598874c40fb81a6302980c98824c004c7c3c601c6206310d180deec146004621c3106180218e18300831001887f403f4607d01bd105e880f40774782f7037440ba219d009d1807407b441da206d01ad1c15a005a21cd106680268c11a001a21f500f51f81d406d4416a203501d5183540654402a20e500651c34a014a202510e280628c08a030a20f9103c80ec8f06c802c88664413200323074801ee81a4435201523877700a4439220c90049186240224401203e23e0f1007110d8882c400c461d1005110488804407847070803088684414200423060802088604410200023c3fc01fc207e10df005f0c07c01bc205e10cf004f0e01e01ee1077081b806b860ae002e10e700670fe04e018e10470803803d8607600b6101b087580358702b00cb08258402c03cc3073003308698414c010c3c00c03f4207a10dd006eec174007421da106d002d0e19a009a100d087a803a8605dc1aa105500150f87280677413ba0ca004a186280228401420f2001ddc0e4036420b2101900f6ec1a400a42192104900090f0f10071081884344014430110076e870841840084387f006f040dba03c005c186b70270403801d83f03600d6082b7405b839bb05600160873041980098386300230401821f400f4181d006d04168203401d41e054009410f2083900337606401a4105208090071070620022086104108000830fc007c080e003607c0b0009ba198104c000c0c3d001d0206810d400540e02801c81064081200220600801f010c6e0780f05800180874041a000a0304800080878041c000c0386800280404021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ce98f3e8360469d30b3b1274c2e2c1b1538e985838365c7b9130e9840082af41b021f0b06c58222c1716084b04d582cec2fc21e7d066c82be24ad30d0905848d80252d30801055e87bac13d60deb044582a2c3d1609ab071d82d2c16d625e10622829143e620e210fd1833e47f5317c30f3e4bea63f920dc905e482e241212166899d4cf3241b5523a98bc4859a27b530a3b0f3e4b6a6111617ba9ad4c7c74739125a98bb682fb273530dd106b84a6a63cc208e106c0486a645521f7904d582eac11161e8b051d821ec47c122a984008fca447c20a3b059d8222c171609ab06c588ca27e5308010bdd821ec11161e8b0f8582eac46530d810460833e25a53088b05ed4d4a61116098b051d831ec47c131299aa88386a4253178906e44f8a614720c391b14c7bf42cf20d409d14c2c6c2dc6098b063d488a6180e0d07050382c1c3e2e0d971414cf7241a65302999488372240533dc905994ff263ebe1e6d1f644df2612c20ce106c04ef267b92097495e4c31ec3d6a098b058d4f7263e66170b12e44d726519209da92e4c2c2c3ce539c9858982c945b1217d290e4c2a2c16f53ec98b4e8fa225d930dd906824db267a223a4916648222c3e4622c98bdd85b8a79930a8b0b354b326157a30c90f3e835ac51930a8b071d4c326157a3d1112f0879f410020a3b071d8222c1516169b06a5835ac47e13549860085af43fb2083918a4c350442931efd04438321c102d3649850382f9a4c931f5506c24e92610020abd0f85828ec1b023b890f3e87c8c2dc63e31043d8340c3d16099b062682c8412993b8985dc8f44257130a5d0b514ce263d16099a91c4c79f47b13088b051d4b62616f60a8b0575496263e16088b04254a6261a0a0b05055187d427d130abd1c0482b0c3d860bc30f3e828ec1c76088b0545829ac1a960d6b04f58bc241bf23f0997f08ebc25e1308b91984828845bc21f3112504cc2675e23df105fc85d641bde08010b5e85d144bc20c45052287cc416c617210582825bc107217d90f7e8227c14f22c7105cf4e0262d7a2f511d18825bc3e8a3b711d7882fe42df20b4319f8cf7c45a0123f19f68831127be30c010fe482f9c3fce0817050382c1c190e16870fc38351c110e3f709d78c30043f920dc70be387f1c140e0b070f838301c3c8e098705238fdc61a820dc905e487f0441a13b71860082af42d7a17591f1887c8c15460cdf1198886c4117228710f7e838e41a82394106b685b7c68e21e7d1e88837ba58e30ce50bd24d1c61c760a8b06b58d78250e30801055e85a0c3cfa0def051d838ec11160a8b0b25829ac1a960d6b0682831144bc21f51050087cc243630801055e85af441621efd0b41879f41476088b0b25829ac1a0a1f51050085d042e3a2ce09058c30042d7a0e390441835041bf20c071998c281c1b8d2331860082f9c102e0a07064387e1c110e0bc90610835027c630b050b71859ac4c630a8b0fdd4e8c6180216bd179089b4443a21fd9041c85f641a821efd044f8301c140e1f8706e482f243e1209f11fa8822e414f20b9f067285e9454421eeb0445833aa43a323810b5e4fb463e6208a10710879324da30c010fe482f9c3fce0817050382c1c190e16870fc38351c110e31209068c24244c413f518511837e25ea30a2117f08cd4477c22ba112a84cd46130e0b070623821241b913551844587baa4aa30abd04b8831c43f2229111a4885be42eb22f9104b7834142cd60a8b0fdd85b8c15c634410f918337c3cfa0d6d0bd185b7a5f23080106e885f6419be089f114885eec3f760c7b044582a2c13161f0b0575820ec1b02171d052e82824197a0ab515104ca46140e1f869148c2af42dc6266105714d24618020abd0b5e822e42f42167906e4837bc3f0e0a0705f387bf413fa1e7d1e88c7e8c5a230ae3052285eec1116096a9488c20041476093b059d8222c3d160b8b052d85eec10b60d8b0571836047fc216df05a6835b419be0bf514504ff8614c60dee97f0c371c6b020a070f234ef862e8a0dee95f0c372467c30d890b3448f864d420abc9ef0c5e8c3cf92de1845c8d7861bde25e18ba28298c148929e186fc830842f420d409f70c5a6c157617bb04a68c6841bea17f50b5187d8a79c316790f7e4b38610020a3b059d8222c17160a6b0b4d82aec2f760d8b04a685b8c1b020bc105fa820343d823561868285a8a4ac30801055e825343c9a22610fc183604101a1e7c9330c37bc2e461fa30f3e4c9861ada35009130c2af43e160d8b044582e2c2d3617bb059d8793415c616e30fc18300c3cf93ba198d082b8a574316b114d0837bc2dbe096b05318222c734317bb05714a6863fa222a098d0c2af4129a1e4d0bfa8da863f061e7c9350c2b8c2dc617a30b91879f2454316b106f785b7c14c61e449250c37bc2e8a0c449450c2974179930a1855e85b0c1b861e7c9790c30043f920dc70be387f1c140e0b070f838301c3c8e098705238d60462430dc905e48350412120ad11310c59a41c320c709510c5d642fb20925044f4f0862f92173304ce836743e7938218b8e87932504317c90b9982ecc2f6609a897e0c5f2410fe1f5f04d44ef0618021fc90b5e828f41b921f8706238291c2c8e0a07058387c1c190e0c0706738379c17ce09870fe385a5c1a820bf906fc820841c720d71063887bf43e8608c3068e834cc1a3217ad0585830f246831fc906b8825c413a20ab10b344e506180e0d07050382c1c2d0e1f8706a38372417921fc906b8825c415d20e190b344d1062cda0aa30b714e1063cda08230b264c106180216bd1e408281c180e1e4705f3835046b02238185fc8f6061c460a230f7e4d60618021fc90be387f1c160e1f0704c38291c1b920bc906d08362418e20ae90b344f20618021f8706e38372417f216f9051185e841a822f018b5e8301c110e0a0706438371c102e0bf91680c388c3df93501860087f2412e20d710b5887ac47c0316d104e88d8061a821669068382c1c1a8d32018f45838aa440317c904b782bbc13513401840085f243e160c2b06c085cfc1351) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0fbd831ec756a2d6506714ead614c60d1e955aced542f46086305b18e4d4686a0a5d1c5ac5ccc3e7a1edd0b9687f3414b6165b0f2d8222c1516098b061587dec11760bfb1b1287eca726b0abd0b9982f0c3cfa0a3b049d8222c3d160a5b067d87ecc12ba0cbd0fc689b52686b17c90b99897541476093b044587a2c14b61f3b0f7d833ec3f66095d0f9e832f44b4a1769196249756157a1e7d0bfe82ff455aa3ed584458296c14ba26d58f9e85cb41b992ad58be485ccc18561f7b0fd9825743e7a1edd0b96826a41b9a17690f2d833cc4eab098b05fd4ed562f920abd0b998d254494a2d250bb482d443ed216dd1c2a87ecc11460ce30bdd87eec11160a8b051d827ec19e60bfd0f3e87b0c472938558fbd823ec19f6088b054587a2c2f760d5b049d8338c2d9a222491cac2af411460ce30bdd87eec10f6088b054587a2c3f56096b051d827ec197617f91850833cc17fa37e506114d2562f920abd0b998ef94111617bb0671837f4154608a3190a87ecc2dba1f3d06ae83334135a0d5b05ad82a2c13160a2b071d8201c13521e7d05ea8a85613060c0a990ac2af411f60cfb057d82a2c3d16098b06b5824ec18d61e7d0bfc8df9617061645068f4ef962f921733061587cac1936095b051d87dec5aca0ce30fdd82a2c2e56165b127287ecc12ba1f3d065e820b43dba09a90f2a8e46249cb08010be482af42dba08bd0f9e836b42f1a0d5d06c1826a417aa2365850c82a8419192d65855e85ccc1bfa08a30f3e87ecc1b0616dd06d64b9962f36095b051d8353444492a65840082af43d860bc30f3e828ec1676088b05c585d2c1b1617b10fd885d044f4b166106c04ee9618561f7b04d487ecc3dba095d0f9e4d69615160d5a92d2c5f24157a17330f6e85cb413520e2b069587a2c1716093b0b7d879f43f6617fd04ae83732494b17c90b998b4942dba1edd04d4830ac1a56088b05c585eec2df6232586718f49611461fb29692c7cf4139a0acd0671826b4708a17ba9092c595416093e2585ea8302a5c4b165d0f9e4d8962f9209a9112287954658a0cbc9112ced1415793c2586c1879f2584b1e5d04d44d096100217c9055e85ccc3e160c2b0bcd8256c3ef60d8106a68c514164216ad0fdd87ab42dba1edd054585e8c448a1fb304d4827ec3cfa1e551d62c2c8c558b171306794cb16157a0b63067985b4c17fa0c229262c20042f920c3105188a9e2418b17330431832b43f660b5d0f9e4ed163d5a0ce306c1837f43cf93d458ba582b2c11160b8b0fbd829ec628b0abd0b9982b8c2dc617a304318a412748b17c9065e82da4159122458be485ccc18561f7b1d1c826a2708b088b04ad4a11647520dc89822caf841a81204592028fe163e16168b06c58222c3d160b8b0bdd833ec16762ad896c2c20043e161f7b06c08ab641c42210490c2c797445093e85844e8e2125d0b088b04c5820ec750b089d15dc8f214197922858b2e8c812790b165d1642cc81411793485844e8dfe2490b0bf106744e2162f92173315dc832f4117a165d0f6e85b74760b09a90fd9834ac171616fa9e82ca6a410012d059900824ea6a0b174106c0494163f460c631482c79f416461fb29082c5ec414f60b8b05654d8161a5616dd05c585bec3f6532058be485ccc18561f7b1a02cb6e4135124058400829842ec20d809802ccf841a812005840082d8418c20d809bfcc5f242e661f0b0b458222c3d160bdb0715833ec57720cbd045e8c7e67b7209a890fcc5a6413321668977cc7fcc3d6936f98b2e89be62fe61fb29d7cc7c7419792af984d48cbe617e20ac8917cc241c108d3cf984008227415920cc90bf8822241b0130f984938241c178d3f7985ed8222c14763c991e3c4ede62f8e0df895bcc2f6c1076237984458262c14761f7b063d8ab6272f30d0905e44a5e613e20bc898bcc33242fd208bc9f3cc300417f20df9061c831e41a812a7984d4821441b0122798f2e833a278f30abd0fed820ec3d16098b05d5831ec19f20af90b7182b8c10863bb98501879f25773089d19dcc7974197923b98628836027b73165d16dcc27743f6535b985658cae24b7308010be4828ec12760b3b044587a2c1716174b07158362c65731fb10438831442ca238989a5cc2004157a1f0b051d87dec55b2087b0f4582eac15f20cf9046c833641b020db90f3e4b4e617b6083b04458262c14761f7b063d8f26455b12e39844e832f26c731e6d053f498e62fba0b189d1cc2d743f652a398fe487a641b3216689e1cc26143f6a16849a1cc7f6417f124398b7182b8c3e460ca317ec480e61116174b04384bf66157a17330fd18318c57b31e7d19ecc7ecc12761e8b067d4b7662f921f19044c826a273b30c2b0715834ac11161e8b05c585eec127616fb156cc2af42e6616e3057187c8c194624d98f3e82e8c3f6528d98f3e85e8c1bb920d984008956411161f0b1f2c836043e460d610b7182be410f61e8b05d54956610022859055e4a566111609ab057c4856613c208709f2cc2004157a1f0b051d836043cfa0d6106dc85c3419f217ab05c582e6c7041285984d585eec15f21f790b7182b8c1ac208430f918f3a2673316a11c2048e663f2a1f590f5a8d6661c360d1b044587a2c14760bab1e4c87de25d332719043d4da662e8a0d1e934ccf26475333d89070d4aa663e7a32998f6e826a245330cd10bd84f266157a09c31fd44d2663cf209f8924cc2a2c2cb5389984d4820c41b0130999694828ea41331f53048e4fc6617b63529041d4dc6616aa1ee8938cc7a2c2ef53b199e64822125633098b041d4cc663d161fda918cc7de41a420af8968cc7d543d0935198f6282fe24a33083b045e4e46615da0ce8948cc34242cd13119865c8a5a42f493e198f858362c11160b8b0bdd82cec47c132198fe485af41a0e088705838321c1a8e08170b3487bf42dd20b030f81834b24fd30c011f0087f2257d31f0b06c04cfa62d723d1091f4c7ccc7b920b33069982a4c73d30d530f394a7a61b921f870b238281c190e1e970b4b8a0a275d30801055e826e43d72) (ReplayFast.packedGroup 6 0x17451f31c298c2c8a1ead0b2185a8419192a638f6e8968c7746088b055d85eec47063863855e8be8c2d460dfd1fd1c9e8c15c52fa393d18338a6f47083905fc49e8e2e8a081e9dd1c5ccc2f36095b0fbd835343f66086304d64968e43460a3b044582f6c5c4921a3840082af42cba1f3d05ed85f6c6a86088b054585e8c3e560c9b0bcd8256c13f61e7d06a682c8c2e2633430b5649c8e15420a189d91c329c154e0a0704838269c132e3bc89a91c8e0c6a852523911282b8a724717bb14818222c448921238b5a8b76418560a2b0715824ac1a56088b054587a2c13160b8b0bdd8356c12760c5b0b7d83534628a2383111249f0e2e660b1d1da1822d42d6a2dd90615828ac1c56092b06958222c15161e8b04c582e2c3e7617bb0f7d8356c12760c5b0b7d83534628a222518508f26410c617a3061187ecc2cba22829da1cd90c47063d4299a1c33cc1c6a23649ea1cd50c5a87165d065e4d50e17b6083b04458262c18f6081f0ba28b99415c536438b9988e0c50860bdb044585e6c12b61f7b06a6826b4708716dd0fd94a10e2e660cbd045e85b743dba1fb30b7d82e2c1a561e5d17e048e0e14c6081e9ec1c26a43dba08bc9ac1c318c1baa1e449cc1c5efc18fe08df10c1ca8e464c13e8386008791c1a8e0a0705838371c1a0e30ac9141c2af41646299d0b714d20e3e320899064c8d0041116084b0b4d82f84149937038b9985eec5206088b04ae88c0e3ef61fb29e81cb76411792d038bf9822f26a071723167e4940e151608fa9c81c3714124929038bdd831ec1116098b0615820ec5bb20cbc9d01cb00c117a0cbd06ae825745ff92c03855e82f6c1076088b04c5828ec18f629fd0f3e4bff62f920abd0b998c814111617bb14fe879f412761e8b0715833ec680929fd85e185c8c3ec521fd86ae8c8127dfb174505ed8b4b411160dd50fd5825ac2ff21e449e7ec9cb43c8d2cfd85e185b8a69fb0c010fe485af43e66307d0ff18204c18260c73053987df45c3a381d06a0837e4180e0e0706838281c120e0b070f8b8271c154e0d4705198a8e42f6a0c710f688e1f42cd12c7d8b5a8b7647f7a0ae29c3ec79e450fb164905b24c1f6437a169d18ce4fef65b520c2a97decb4a4117937bd969689ef6117a0cbd0f6e8e8b2677b0abd0b5a8b76419c60ae30715837f43d16093b0f3e486f618021fc90f9987a742f3a085d0b39832dc2f9e09df0f9f82ffc5a7a0dc705e38281c120e0c0704138249c1a820ad10fec831c410ea3d3d8402832125a7b0c010b5e82fe41bf235490fec822e414f2174304618247c1a820a5f0ba282b541c0e090706b3821b43efe0a6d05318f7741ba2097f16ae8338c2f76088b0fd5825ac5a393ddd85cc831c25bbb0c010b438261c140e0b07060385f1c61593edd860085af412fa0839178082fe41a8217c70fe38f17415a20b070f838320c130e0a9715964fd762d7a35490f7e82fe466620be695aec2f6c2f761f3d0b968338a5abb0abd069185c8c11463c5d05fc837e46a9208b9053c8247c2d060a5f0ba282b545e393c5d86008371c178e17c705038241c160e0c0704938261c1a820ad10fec8bcb2573b0abd0b998338c10c617a30fd98e8b43cfa299d85fe833ca633b0c010b5e87ccc5c3a0d4106038281c1b8e0b170f8b82fe41bf235490bec820e43e8622290499821cc1b252f1d8f3e8bf641c76093b054587a2c1ad6086b168ec5fe41489351d8b9987eac12d61f7b0bfc87ecc7c3b0c6305224b8763f921f33056887f6417f20bc71c0e8241c3d2a0b95049383212703b0c0106e385f1c140e0b0706038791c130e24ac9df6cc2841476088b05ed8ebe27bdb1767067387db4183925ed860083844162208df063f879fc126e36ed86a089bb6180e0d0704438281c160e0c870f8b8365c102e3f6c9c76cc284153a0a3b1694832f27edb16bd0f99888a47b920b5304a982ccc3dfa0a930f394b5b62f920abd16968ad343ef608fb067d82bec2df6088b054587a2c13160b8b0ba582cac14b617bb06a5835ac2d16093b0635834ac19c609a906fe82a8c3cfa17f905c188cb4709a0d31040f496b62d7a1f33067382f9c3d2e0e1d0f7e8f72412a608390f3982fe415261fc7059987c1c152d24ad86a08a8e415a20c709856cd0e41a8120ad86a0838e43df92f2d86c2821d418e1272d850387c5a765b2a3906384acb618e21e75059948cb610020c311f164b4b62e660bdb041d8222c13161f7b063d88c927c5b0d81126282f34198208709d16c5f242e66095d06ae8ec12785b17c9055e87cf41aba09a90615828ac1c56088b054587a2c3e7617bb06ad824ec19c630a106fe8333418460d8305564a736157a26cd06c18d334155a35a5051549b36157a1e7d0611838ec15a60a8b0ffd8302a699b0abd06c18260c771a0c0b05ad8262c100d2f4d855e8256c14763c2505564ad362f9217330f9e832f42dba1edd0f9687ecc11460ce30bdd87eec11160a8b06158596c13f609a906e687954589b0ced06794d1362e6a0e3505324e13610020d810b9883544148a0bcd071a8370419d13b8d8be483574199a09a9040c82ab25b1b0abd0f6182f0c3cfa0a3b071d824ec11160a8b0f4582f6c2f760d5b067d8d23410c60b631c9a4d2362e660ce3045187ecc2dba1f3d06668abd25e1b0c010be487f24157a173306bf8ead45eea0a7f0f6182f0c3cfa0a3b071d824ec162a088b054587a2c2f760d5b07158216c19f60ce306a687b1455ea16dd0f6e87ecc135217730651879a4197a1eef058e837443e220b991f84831c417f2168704c387f64140e0b0706038791c188e3044957ac22f42f1a0aac917ac2004186224c506c087d8410e138f58400821c419d20d490fa0820425eeb0abd05ed820ec1116098b051d831ec19c60dfd0f3e87b0c14fd39758b998a5d62cba1fb298bac2af45b6a0a7f0f6182f0c3cfa0a3b071d824ec11160a8b0f4582f6c2f760d5b042d833ec1a9a3ab517dac5ccc19c61ead04d685e342dba23b5865e8f6d62ee61fb296dacaad417b6083b04458262c12b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3207955a8b01c7b36171e9603c31fc180216bd0f9989bec3cb20d590bc785d3c44760bf904a98371c178e1fc705038241c3e0e1e97049382a5c3ce63dc9046a82ccc15e60a84937dc237c5276093f127d8f66c19ad3cfb8f8b82cca59f70bf9187c8321249f728fb1ecd87dda51f7234b1ba58af6c18020abd0f9987f4471763dbb05c087f6417f20dc70fe38281c3e0e1e97054b8f72416660a131c3d8222c2f760ce306fe879f42d063f5d0549891ee12a61e729c3dc5f242e660c2b0f958326c12b61f7b1df2826a43f66281b0bb48a3aa7b7717c90fe4886ec19c617bb0445830ac457521bb8be487f242e6608a30fd985bec17160d2b115dc26a43cd21669060082ac46dd938bb86008bf6c44520bf906fc87f6417420d40939dc5f2415460ce30bdd8222c18561f7b04d48ad3416a23be4949dcf86c7b361e6e909dc2f9c6d560a070b8587c5c1a653a3b85cb8321c2e8d323b93ed859a244770c010b5e8796412b2174f0417828bc165e1ef9058a8bf6e1b8e25730fe349f6e54721ed106384af6e100217c9055e85ccc6f7a0b1d106d8222c3e160c2b0fbd87ecc12ba1f3d15a687b7477ca09a90bb48354469d60d810f3e828842d063edd1fae4836e2f920abd0b9987cec2f760ce306fe8228c3cfa1fb30b418360c2df63deb05c582b743dba0d2b1ecd826a43cd21fc905f78247c2cd22a391a7e82924605217670fb6896b260b71f2d16b64816e120e0ac7058c4be6e3dfa3dc91d2549e6e2e661f7b156a87ecc12ba38b49ecdc5f24157a17331e1685b74745a389b0445830ac3f56096b0fbd826a42ff22b4d0fd9879542c8a34eb05c1879f271370abd0b998296c2f7632f306fe8228c3cfa1fb305c1823ec15f60a8b04c5835ac1ab60c6b11f585fe43e5a16449f0dc28ec1c76093b044582a2c3d1617bb045582a6c1ab60e2b067d8338c50370801055e85ccc11461fb30b6e893943e7a3b8d06c1885aa47d72d6d12914f7ae2f9217330f9e8f0b4117a2a8b066687fa4155a29cd06ad8940c3f653aeb84668b9aa55d70bdb1fb5832f245d734851e75cf4147ef12ceb85038339a69d70abd06fe82ff451d70ce306798f5cc3f753f6b855e85ccc157617bb0671837f46355336b84d488dae3cba1f3c9eb5c79cc7b921e530699495ae186224c51c7a4a5ae135a0aad10b5c228419193e6b917a8a9925cd71fc9055e87ccc7b5621ab0f4a82e5417de0a6318358237c70d70bc30f61879f260d70a3b044585eec19c60d2306e887a14124e09070f438f7727b5739ab04378208c18fd25ab84838799a7357374b06e88f772635717730b51486ae595637ca9f55cf26469d224049b55c7ccc17ce1fe7050382c1c3e2e0d9718654b2ae157a082305e187b0c3cfa0a3b071d824ec11160a8b0f4582f6c157617bb06ad838ac10b60cfb16ec835345e9617c90fe485ccc3e5e0a6317da8338c166216a304d485dcc5472364b0f34832f4130e1669058e82c1c188e21289be5c5ccc3e66081f05318bd2c1b5e3c9904e185f0c1476088b05ed82aec2f760ce319de85a8c12e61773065e82c746c96168704c38281c160e1e97064b8c32e7b921e7304a9834ca5e97364b1ba5c261c58962ddd0583859e476f1234b8b5e8791c1a8e3e83050382c1c1b8e1fe705fc837e410723ce09b25c37447659264b8faa8337274970b5306994a92e140e0b070b438351c63252c4b8b5e85a1c130e0a07058382f9c2f8e37a30f7e4be2e3fa2387305618f2641b5e0b1516b98a8e44b1621730bdf4962e74162b0b040f8298c7dfa1f3d16928257477ca2da91545c2af42e660ce31e16837f4199a1e7d11128260c1ab60b5b05458262c11f608071f1287eca56171f19045a8b76418560a2b06958222c15160b8b0bdd87bec1ab616fb15ce82d8c5ac93a0b8b6e87b74745a33f31bf9822645bb20d3d06158dc0c11160ce3052d85e8c4b4937f39c798222c14b617bb19794cfce157a173305b1837f411461e7d0fd982e0c11f60afb05458262c1ad60c6b0bfc85914103d32f3855e8ad7419c60dcd0bd185ff43cf938f38be487f24185609a90f34859a41c320ab1040f8298c6f7a0b1d1de04f5ce151609fa96b9c791c6662239292b9c281c3e0e1e97054b8a0a242e70c0106e88d1cc17420df906e385f1c140e0b070f238261c632534739f418b774632538738b8a89cca50e708010be482af415321fb10bd885d0469663cb318a285b8c15c61f7b067d85e8c11161e8b0f3e8592c19b61f5b04018300c19a21f6904b488ace2eda081c9e59c5eec111634249a59c5f242e6623e11f8c879442f7624a504458218c77492733855e85ccc57a608630bd1879f4606623e11f8c85c8c2f761fbb044582a2c18561f7b0b2d827ec5bb21fb304ae87cf44daa1edd07018bf043caa0cf29819cdf4c3ef6088b0bdd8884a6fa731450bdd8222c69252bd385718b1f42f761fbb063d8222c1516098b0f85830ac3f56096b064d85e6c12b61f7b0b95827ec107617f91dc982e6410021fc90b998207c6b061e450b228de4c3f660cd5071a8275415aa08b906a68257411462fc1062f8233419e61f531c2987e441aa2285306c08281c14420a870653836c41c321f649c29c5bb419d1285386b1828f42d0e0b6705b6835c26f2708011f3182af2772708bd0b6e87b7472452393860082b0c79320daf058a837e417423e8298c9ce60c54721fbf063889f0c42462a631a918bd8c6926088b0bdd8bc4a69270801055e87eac12d60c9b0bcd8256c72c52f13910988e0c2f922e131f0987cf416ba09a90515824ac1516098b06ad8316c1a9a09ac9f09c2b745fc52e138b9987ecc2dba3ba3044582aec70c52213847d82bec1516098b06ad8316c1a9a081f0ba28298c4a452fe38be487f24157a171517d182c8c3cfa16831971859a43cd209a90515824ac1516098b06ad8316c1a9a1ead06c18fe8a65c71fc90558838641b921f87050387e9c2ece0ce706c687db414392f63840082af41c76093b054587a2c1ad60a9b06ad821ac10b639638bfc83534103e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb50bb4837d41799216f9dd78386a7cdf080105e082f626cdf08010515838ac12560a8b0f458262c1b76168b062d8598c169a0ab906c082f042d822e0f06ae82f32775f088b15d7c7b6c1bb933af85458276c1bb93daf8ba585eec3f620cad05714e6be1a8e0b07068387f9c6dae2eaf99fb88d2a6d5f0801046082762755f080105ed820ec1116098b0f958332c143217b104908d412615f1fc905e487e1c108e0a0704838791c118e16690f6887ba27a5f0a5d0f9e89c3c1039252f85d587a2c525f1fdb11234c4be1ad23a2e9097c200419f208c10fbc4d8be18921f531ffb4e8be2cfe171d1b87832f2445f388f0b344f0be12360b1b1a17c2a2c131616bb063d85a8c2dc5202f85ed85f6c10760c3b044582a2c13160b8b061585aec18f6171b141085b8c3d6a0a550b514873e3fb6083b061d87a2c13160b8b05d5831ec2e360af90b71838143d6924cf85038209a719f169b05ed831343d9a0cbc9fa7c20143d092f4f845388be43d91274f918c82002769f3fbd16ec4ad3e11160c2a99a7c30041a220a111b764b53e17920dc905848e53e10920d4094a7c222c3df5314f856d85fb2429f097b04294f93e70d60abc9727c344414220d409327c2974749f0df505f64a93e1192324f865e8893e66321fca9e27c7d24159216e504c44913e16220e1106a04a13e3e661e97123d898da7f1f08e5048a8313c1be209249dc7c59a4571f3a3b0f394ce3e2dca318e91c7c5d4410593d8f8b998256c3ef61fb3043185b741359318f840085f24157a0c590b2c8253c179e09a90b6a832242f493c8f9f9b8f2647451348f8bed8ec3c1bd9388f8fa987f542c921f649047c227417e22bb91b87c5fb44e1f17db1d87c2a2c15b52b0f8f23859a2661f0a5d171c48c3e43f21fc89e87ce10c2e652d0f8f9985a5c172e3d6a9c87c294410e1290f950785cca621f095b0fbd8809c15592e0f846c82b6412a9260f86728e83e3f2a1eb49507c2f6c1076088b04c587dec18f628769207cdb5c110e26ed06438205c67ed3ff796cb87b225fef17f91a8e8c4642d720a5295fbc2e647f9133f79ec085af247ef1f1105374f7de2f9217bb063d8222c13160c2b041d8aa6243ef17d918204fbde4dda36d6977bc7ae4157217d4937bc30042d7a304105fc82e0467e13cf79abb87f3259ef3f191a9b4d3de1a2a0d56927bc7e1c2c8e0a07064387a5c2d2e202897bbc90143f6137778584824e43d4a0bc919bbc8be4114d23779a5b820027aef0e3706078971a6aef24990fdd495de17320dc89cbbc338c14c60b1e98bbc2af417b6083b04458262c14760c7b115b4a9de2e6617bb0fdd8222c15161f7b04fd833cc3f65287790138338a60ef17c9055e85ccc197a0bdb0bed820ec11160a8b04c5828ec3ef60adb04fd831ec79320ce3043185e8c7d0e17fd05fe88a0c1bda0b9d0fd948ade3cfa17a306714b2de2cca1fe49a5bc388416421eac9c5bc2004157a0b750fba837327e6f17c90b9982254192a1eb49d9bc7c4c18aa0b24999bc26e42d7217d49e9bc2d545a6f17c50b524d4de157a3e27156b8971c177a087d0f8e8f0dc6c6f08230667498de2ece0ce70fb683872646f0cf3067683732786f17c90b99829742e3a1f3d061185b743dba1f3b045d832ec11160a8b0f45830ac3ef6165b04fd821ec13521fb304518795419c60cf3067689b526daf0c010b88824441a812ad799738fa5c59ae3697184b4b35e100217c9055e85ccc126a17351bcb8f86469ce23e105f282b942f761fbb044582a2c2e761e7b0fbd85cac2cb609fb1c9387ecc1146095d0f9e833cc3dba0c5304d48949c1b02385706dc8b29a70af0abd0b89833b43cfa26d50f868790a6f2f0801055e8316414b2349704b5897843f1d2d978fc38591c140e0c870f4b85a5c7b920e329f4bc30ac79ce26969b4bc5c74199d26978b99830ac1a56088b05c585eec2df630269a4bc222c2f760ae3053187e3a612f08010be482af47c3234e711f085eec3f76087b044582a2c3d160c2b0f958256c2ff6172b0555827ec175631e70f3e85e8c57ce09a906ae87cf42dba362704518795419e6252706c0836e43ef238530f8982d4417b12be7855e87b743e7a095d1b1382f54524e0c0b0521886a263cf17c90b918db9c648e09a89b73c35743e7a16dd15e38d89a65cf0a3b11138f39e111608a311644d39e100217c91c938d89c1146095d0b7187cf42f761fbb043d831ec3dba088b054587a2c1316178b06158306c1476173b0f3d85cac2cb609fb052585fac163609a90f2a833cc4a4e0d8115538ea9c2f461f0d15d38334c3c860bb90bdc85f52574f2ea70bdc8790c174a3e850b8e833b470a60dcd0f2887cb418221ea09753c314c2faa0bb90f214ea9e594e0abc9553c2af43d6a1ed31a538b29e2e261e7c9a53c5e8c3e1a0ced0416837343ca21f2d1e938790c18a616e506d287a842e3a0c109e93c5ee47d0a1f130ff24949e1aa238529c93c5b74448d29278400824c44e460dac9f13c22f42dba27bc9b13c5ccc444e1fb311f08b6a43ef522278b99828ec1276088b0f4585eec19f6302785718809e10c61fb29fe3c200415f21f7906908ef1e15c20d8095e3c5f2412ba1f3d0f6e826a43caa2ac492e3c5f242e660ac316c68ad1c793209c3051d824ec11161e8b052d87bec19f63e1b043182d8c4f7a1fb304ae87cf456ba26d512d287f342ed22c4c95a3c2af4650e08630bd182d8c788e17331850824ec3d160cfb0fd98257477d93647860087f2415e216f104e44c91e3dba2247852e87cf2788f3e870bfe82ff47daa279a9c23c5af4180e088711148281c190e0dc7040b837e4570f1f430f7e4ce1e2d7a1e4706a385d1c140e0b07064387c5c3fce0b9717cd4fa1e157a1e7d0611828ec11161f3a9543c7f742cd13287852e87cf4197a16dd0f6e82c744e763e1b182d8c41c1b5d3f07855387d925e0f1fc905f385f9c3fce0a07048382c1c2d0e0ac706a389f6c2cd20a49058c4c41e3d8a3e069083c2b5412893e07858a8c81c141e093f05678aad44bd9) (ReplayFast.packedGroup 6 0x16d90be685da412a97fe18be482af4d6c24ee105de8fde4a3c217bb0fdd821ec18f6088b054587a2c1316175b1a5c8206c15b60bab058d82be43d6a0d030b6c8240c12aa08e906b488acaa3c31733057185fcc18c608bd3770c5c74103d4ee1840085f24157a173333509860410b20c590b2c8220411160af904a58372c18561f2b0f75836ac17560a8b0f4585aec11960d1b043d87ad42dc60ae30b51837cc2fe60c630482829543f4a087104d4822c43d120a18b5b0c2004157a0b750bba836f4bac27d61a0b0821eabac316e322b082be4eac317ab05c582e6cc1414561b0b087ad41c0a16a30b5d82a2c3d3660a0b0b0c346c82c31e8b04cd98282bcc30801055e85cccf9426ba1055995e843d1609cb05d58266c3eb616db049d82be419f21f992a3082dd42eea60a0aa30c2af42e661e7d059187b641a0616d9048185b8c18f6098b058d87ad411e61e55070488acaaf431733068d821ec3d6a1f730b715ae86157a17333d5097684129e0bcf05de94a82bb430abd1fbc8f084cd4249a10445826ac2f760af9050185b8a93430abd0b99828ec3ef61fb31f9b8f23c1a360a030f4582eac15f166a1855e88e24c3017aa1855e85ccc12be173f06de94a863f6661812150c222c3ef57ca1840082af42e664f213e9082dd42eea095f0b9f902843f661f7b044585a6cc1433841071f502861146095d0b718d5dc716d4f21840082af42e66085904a782f3c15f209ab05d58222c3d161f7b043d97082fa430abd0b998fde478427a210f3e85c8c2dc63c8f0bdd87eec10f6088b054587a2c2f361f7b0b2d82eac169a1fb3057c825741a060dccbd10c5ccc1476093b044587a2c1c3617bb067d8fcdcb8433d250b715b086157a1733063e829f43dc609e306f182f8c2fc60bb30bd985edc187e0dbf05ff87ffc137a17bd065987acc19fe72c12ce08a08418560a2b044582a2c13561feb070d8296c2f764ec1057c833e415c61eb51b3798602b38366c11f0f8b47c958171c1857c8341417561ff90f4585e1410f60ae2a760c36ec1b561fbb160f59b0663de61812e608222c3db64ac186ee88daae58309e90b3f85c74e98142c18fac9f3063f2a0d24ae60c5f6c107621cf1a175d3066bde0b7f32a08222c2d7a49810b2f831243ea664412ea087b243cea0bb511878791c128e0d4705038241c160e1f17055387f9c1c660d330fb285c0cfa830b430f7e57506180209f10be09c50414426940b2a0c5f2417b661812ca0c3064117969418f858326c84817141860085af41a826c0106038381c2e0e26ed05038241c3e0e1667055385c9c178a0d6d13f485d9416863218a120c2004151a0d810f2687fd4e8831e9b1d8787fb2c88316bd0fc39d0045b2e0a070b8185d9c19ce0be72cc087bf2ff0316bd1df782dfcb4020ac33a808cfdc2cfe0a6f0b8e97204cd020cff24c08597c18921f5306e48b65c3f0e1703050387bf42ece0ce72cc0c5a343eda091ca4c0c5b54577e088b30c0c26ac1c360abb0bdd82be43d6a16e3070285a8acd031edd045e85f6c10760a8b04c585aec18f627ef0b718873c2d455c81be809a20450420c2b044585a6c17b617bb152f822f2d10308010f2e8a40c197a0ae305ed85f6c3fb6202f05318222c15161e8b0f858306c15b60bab0bea85fb419f208090f5c83602fa03277f23009b4063cba2820a680c5b5410c97501860087f2417ce1fe7040b8281c160e0c870fc38351c110e0bc906e485e2410924e0193ff859a2ec030d8904d882c62cc030cb90fd251806197a35df158f56806757e3fff067f5280619d60aeb044582a2c185617db19dc8a082d8030c0112b487f22e80316bd0fc38591c140e0c8705f387a5c2d2e3dc9069988fa42ea61efc9fffc98fc2cbe3bff0b3f49ffe12120d409dffc5f242e3a357f13bf8a0843cba29031aef832f4453e0bdb0bed82b5411160a8b0fd5826ec1556166b056d85aec3ff216630bf682b8c19c60c090404825a410462ec90b5149dfe18560a2b044582a2c17b609db06ee822f26aff09e90b6a8aefc111609ab070d87ad41ada0b1f123f829bc3d8a3501143f8dd2c133e1f9504f7491fe19720823067c4a1fe3f92168704c38281c160e1e4706238e5e42cd12bbf840085f243e161eeb064d821942fd21689045e83604151a1fdb0ffa87a2c13360a4c9d5fc20042f922a3f0f6e859fc2e3a08bd05ed87f6c11161e8b0f8585aac3dd6179b04ad8266c1a9a27ef131f8597c10ca1fa506f485a24135a0d81053187fd43f72082304a6498fe18921f5314f44a8fe75be16bd0b3f85c74197a0bdb0bed8222c15160c2b056d8a0842fda09f1060482f24133e164713cf893da7bbf1e930f7e4b77e11aa1e729aefc5f24197a0bdb0bed8222c15160c2b056d8a0841ad217ec9d6fc797450420c2b05158222c15160ceb070d85a6c17b60abb0bdd827ac4dda2b9f04f7859fc2e3a08bd152f8208c14de1ec51f84837e411723a5f071a87e543f4a099f1f3c8597a74bf225f0f5a4a97e15c608ad0f264897e3d8a3f091a8c85d641a4a099f1f3c8ea7a60bf09f1194f4817e100208710fd8830c44771279f8f4985a4c7b3d2b9f860285a8c72ed239f85e282d927b3f36ab06438ec7a6b3f0dc90fc38311c140e0b070f4b8a13c174e3dc9046a825d2753f165f056a82c7a653f0b2504cf48a7e2f92389f1c0f8c4bc5041249f8b8e859fa713f1eb5070d85c6c11160b8b0f6d830ec6fdd271f8411859fa763f2d0f0f7e4ac7e18763e1f05c585c6c3d692d1f8f6d8376c1116098b04d585eec17762c1e9f0fc2f6c3fb6083b044587a2c131609bb05d5831ec583f0cf9057187e142cc5381f8615828ac11160a8b05ed8276c6fdf0ddd0f9e49fbe13aa0b1e9df7c29742cfe171d12f748fbe17b63def844587c2a5bdf0d0706a04d7be14ba25ef86fa8d23c197929ef86b08ef1a63df17c91bb7829743e7a0bdb0bed830ec11160a8b05c5830ac2f36165b0b8d8a084169a1eb50bb482f341bea167e9bb7c59fc675e17c9051587e6c2cb6282105a68357442de)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b051d8266c18f63ba0b894c32f4117a165d0f2e82b74640a088b050e85a6c121a1e4cb314c2a0c570d46298b99832f46df208bcb514c5eec18f6290304458262c2cba7c298f2e820ec59096c29850387c9a98530a39053c87bf2a85308010be4896e49f922ad90fbd833ec2df6088b0f4582e2c2e96168b06958cae29f9308010be485eec14f6088b05c587c2c185635b8a5e4c7d844f4973c9855e85ccc2dc60ae31a818228c8b920ba30fc187ecc854238cea2e4c2af42e661e7d3a18828ec2fe62fbca8e4ccddc194961c98b918228c49b17ec9840082af42f76087b044587a2c3e160a3b05d58266cebe20cf92624879f41b72164306c082fd470816cc993a78360299933cf70b715d32610460aceaa64c20042f923eab17bb821c4721e1e511c4c5c3261476088b0ba5583265a0a2dd8a064c2af41c7e2fc11682879f29e931f3306038341c140e0b0707138309c1b2e08050f398368c3d096349861a879ca869317330fd985a8c3ef6088b055d5d5262f920a3b049d82cec11161e8b05c58592c16560e2b2bd08362c1832240504d4823442d8a0dd135248a5e419d17a4986038a92c1a0d6a498fc38311c140e0b070f238261c18e21fd118c95b12684e20c2aa624c5eec10f6088b0f4587c2c1756099b29045a126157a09ab0bdd833e410860ae2a024c2af45bb22c7d06158210ce2e177898b9992c242f76087b044587a2c3e16179b24d082eac1a9a0db3057c9dc2419f16d898b99822cc2d6672890b7185eec3f76087b044582a2c3d161f0b06158306c2eb60a3b0fbd87b2c2e560adb05d58b76415f20cf92a30838d4c3a17289855e85ccc16461f730bb9879f414760e3b049d82cec11160a8b0f4582e2c165609ab070d8286c1c560d8b057c833e45bb24f09a0e887ad2ee130801055e87af43db20d810f908f63ccea14b09855e85ccc2dc60ae32a8487af4d4e20db30ff98218cffc155098b998f0bcf81216a31f9b82e8c15767109a15087ecaa2130801055e85eec10f6088b0f4587c2c18560bab04cd8bf047f8e0cf90b21836e49be23840a904cff1cc8120cf8a104c7d542cd17c09855e879f4c2220a3b0b718222cbae16409840082af43db20d0319cc83602901317db1a17820eaa0130cbd148185f6c2dc65ff1854585aec2d454ff18be485ccc2ee608f30b71831ec7246098b058d820ecb2821eb4b1f8c34b487e325ab0f435f7c6129a1e4d0b50937c617820d80baf8ca7bc100155f18be485ccc3f6632050bf98202c11d22bc90571547c63ef617c90b99832f4117a4af10fd991bc4448956f19fbc82b84f9e146f1860c82dccaf4227190be952bc62e6617f305f982b8c5d320bd2be78c200417b63f7904459f5c2e9e30d55070a824e4194944f1860085af42d0e1e8705038241c180e082705f38249c1a8208050f7e82f44167209a31e1c51dc616727b71851e82f4413460e0d06c2824b411aa264aa1b8ccee413517d7186b08afa2bae30abb0b515b5c61ada0dd10f385d5c62d36099b044587a2c448a1fdb065e5a5c63dca0ae50f8f5c5c6111609ab067c585c62d7a1f3306b187f8c10260d7d0491824caace3088b0f85890128ce30c0106e485f043d916a71855e8280c16460af924d0909c6111609aabe38c2004157a17330bb99a1c410b20e2f057c87ecc854209aab438c2af42e664eb1067c826ac1b560bab044582a2c3d161f0b0bc5830ac3f5609bb0fbd859ac2d761fdb0fd9826f42f7a08010be49a6c41b0245b1141083064c46145b186ae9bcc411b216a2b4d8c5f24584a17c904ea87fa417d216630f5082c342cfd4eb1840085f24157a1733042187e14ce620af904d5836ac11160a8b061585aac3f56179b04ad826ec3ef6166b0b5d8598c3f6609bd37988a0842daa0c190ff4821e42d424a30b798c5f241aba1f6938e085a8ace6317c9055e8280ce86241313a988b09410020c2b07158222c3d160abb0b45944c2ea6308010b6a821e42d561eab044582a2c15760c8b2898c360411b22b88a098c20042f9216a10f90908c418325231044585e6c12b609bb0b31928c62d5a0ccd06a6548c617b66231924f822f2846317c9177b8286c15160a2b16125d0c6157a2bd90b99590c61992224f045e5e0c610020abd0bdd87eec10f60c7b044582a2c3d16098b0f85830ac18360a3b0fbd85cac1756083b057c833e4784208593c6898b442f920abd0b999eb44493e61d1069487ecc666e64d130885a746140e09070f4b8369c779161d19cba90746100217c90f9e8306413522ef706c0827042d820ce8bd68c5f24117a0cbd060c8e5d4191e6d00b168c5f24157a173306db82ca43f6633370f3e99346140609032f285e3462e66080b05ea87cf4bea208bca868c37245f521f8906a05fd46c8822576afa8d3d442e3a0e36a7a8c5c74181e2c250be459d462f920abd0b9990144192a0e3525289b9442f76087b063d9844411161e8b04c582ef418560bab041d82be478420a0304819f94410160bd519b55f94693425e518b2e8a9dadca317c90b9985b8c15c61ff31f0f8b47c9d823c212c2852946100217c9055e85ccc16ea17750b9f9f5842dc60ae30ff98f87c5a3e4ec12c28c2a2c11f61fb30bb987cf418320ddca028c2004157a17332f30826cc1b6608b33ff09c64468820aa30bdd87eec10f60c7b044582a2c3d16098b0b2d82eac16360af90f5a82164140a34b905ba87dd42f997191840082af4d1220b750bba823d42cfa0b0106de9d58415f264910bdd87eec18f6088b05458262c15560b1b05ec87ad410aa0a2507128c8147a5d64918b9982b8c2fe6416114975a2462e667a11308882b8c2fe65f11129782be2be2308010be482af410b23f790f3e87cf414760e3b049d82cec1aba088b054587a2c171609ab0ff58386c11560e2b06c5833e43d6a09a91707836043e420ca1050c5844610020abd0bdd821ec11161e8b051d82eac3cfa0859057c5e8462f920abd0b9185b8c2f761fbb043d831ec11160a8b0f458262c2f36081b0b2d82eac16360b4d057c87ad41a06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e05bb028aee29c0b296b04005d81617b65405044587c2c40097a05864e87b84cff16a058b99832f4117a0b5d137c58816153a30a12cf49baa2b80b08e9177c88912980b17330bf983772a80b08010be482f6c3fb6083b044587a2c13161f0b0fe58332c10e255f90428825a41b0217210ba459fe62f920cbd1d2287da43f9608710f458232aa7f316e504f287c7a87f30dfd06715f7e683720823053f82b3c11be4eb8aafcc25b43f6165f9b52c970e28bf30bf1044e82b22b3f3177319025a7e62f921fb104389d9a43ed2324ea0fcc37a4106260a90fa45bbe610c60c6306585dbe6179e76b8ab7cc5f2417b61fdb041d8222c3d16098b06e587f2c1996087104b48f13ab9f308010be482af490f20859062c82964129e0d0104409e9e417b617db0fed820ec11160a8b0f458262c1b960c2b0f758326c3cf61f7b0bfd8792c2cd61fcb04cd8332c3f6208712abc820a417e23c4eaabcc5f242e6609a919c7820643fd20a3106f48294cc8620a8d0b9a829341bea0cd1340c82c143f660b6306055e9e62f921733045e8aee4750a3e85044585d2c3f62081904d4828ac4efe0a8b0bf98202c1a960d6b0522832c290f317c90b999eae42e520db31f278a99414760e3b059d8222c15160b8b0ba582f6c13b60d8b045e8cc3c1bba205f2edc5f6e63cba208eaedcc32b455d56db99f27828ec12765e19044587a2c17b60e2b067d832f42f92173315dc8c7e283731f110b57831bc1b1e4eb98b8a8cd3aed73173f043f8f08461323e4ebd5cc5f2454ca3e4f051d838ec12760b3b12dc8222c15161e8b05c585d2c17b60abb0bdd8276c1c560d8b04388f9acfe7208190b8e822f2fe7317c90b99826a43ed21e510f9e9a9a41bba0ce3045985a8ad6731f1104c752ce63e22733986d787abc7c9d63398be18270c1046167f071b8333c181e40c8aa9cc5af43e660afd0b7e87f8c10261e8f0b8a978e2a273244f0600584e62cba78e8a09cc35542fb20aa4af1cc24cc3e2e4e3985038301cb871563986648e9142fd209a8bd1cdb0e418fe1e7f049b829fc127e0acf046f8283c669d5c39972783002d8731fc93eec8255c2cee174f0417828bc165e0a4f3bec8281c3f0e1f17392c82e5c190e1747118794f62efb31fc90f2387a5c461e3dc9242c85a5c190e164729ecc372417921789148c5f7662d7a1f333b6c82bf43fc608130639829cc3f6e1e8f06cf824cc3e2e169705038321c180e1e470b2388c3ceb3176d9849f824dcff320a7f0b4f831fc11be4ad9a1ac85af2e5b32a870f3954b66180216bd226c949647b92170b0f4b8daac140e0dc7288c51366180216bd0f8b9ec64152d48d98b5e879d414ea230f0f238351c140e0b0706e387c5c3fce0bf906fc834cccc520b32b5acc5af42d5e0b570637822bc86b369590f3a88c3c3c8e0d470ba38281c160e0c870f8b87f9ce5316959abcc8f724ad327d990b5e87e1c3e2e759905998351c2e8e1e930b4982c1c190e1fe71d8f5a9661a0e38e92b4c5c9667b924858a92cc2cccfa526858a12cc8c3c670e1e470f498281c79f5745986e482f242f12084936005e1662e16169305995a166813216bca42cc7ccc1a660b3304a9901662d261e72bfccc7f2418d20a69230c53e663fa22f0cbbccd4a642d3d57998f4b8365c172e0a0705838321c3f0e0d070ba39d662c733569934cc9f666140e1e4705f390464eb330c010fe48372417920b0906848c012d3330c010fc38371c3e2e0dc905e482ccc161208a506a085e8413f156998b5e8301c110e0a07064387c5c102e7299a9d482ccaa53316bd378c859d4f132731906038221c140e0c870f8b8205c813178998b5e87e1c2c8e0a07064382f9c2d2e4099869982ccc16a63ddeb78cc30042d7a5319398c87e1c148e7b19850387c1c17ce1fc7288c5cc665a9e0c00a98cc5af4180e088705038321c3f0e0dc70f8b8205c17920bf9051c822943dfa0b5304995c4663e220daea88cc2fe47c520df8a08cc591c190e4ba8af0cc28ec1276088b0f4582f6c1c563d02a30cc223c19ee36470fc38591c140e0c8705f392ea284330abd0f418a852b8331fe50f5a5b06610020abd042c829641a022988a20cc328c19e57819852a859441a09681986518849290330abd0b999dfa419c60ca306fe87ecc3cfa0dd5150a5dfa6157a173305b187a0c18c61e7d0fd982ff42cba1655067958fa6cbd217c8a1f4c28ec1276088b0f4582f6c55d655e9867d918a2cbd30de905f48eabc3f6159e9855e85ccc2dc60ae30bb982c8c1ae60cbd0f3e87f6c2f061e8b2a7455ba62e6608b304518dc0c2dc55ae9855e85ccc14761f7b23148ab643f661fdb2404837cc3d1608032a74c5dec13a564e98bdd8ba1418f578e9855e85ccc9a5208bd1d428222c2d3617bb04a68793415c617f50fc185fcce8616769865e8a40c17b617db0fed85b8c15c6088b054587a2c2eb60a3b0fbd8226c15b6099b0bb6915a610020abd0b998c684c8d21e7d05d187ecc11460d7306f685fb41b820a0cbb34c20042f92085104b4836042e421f48b534c5f242e6617f3040c83772c4d3088b0b4d85eec3c9a094d057187e0c2fea45c8b234c2af41806080306f6561a63e660ca70f4b8e7a416c95069860087f2415e216f10f789f6a42d3a67a8bbd4c2534180616e2b3d4c2e643d921f8705038339c87514ba98b5e893dca75316930f498ec7a8753712905075f6a6157a0bdb041d8222c13160a3b0fbd831ec2dc60ae330d482c8c3cfa1fa30fbb586a62e661fb3063187ddabd531f7b2af85baa6157a51f1044585eec1af616e3057185f4c17a608030bc191722a5531f830f2658aa63f9640a8a154c2f2c3f96088b3654c7a2c3fb63a84ba54c5ccc3ef6351d06ea87ecaf15317d90652562a63dfa1e930519522a62e3a0a0eb854c5ccc11664ff0b054c2b041b0140a98be48f3e455f15f298be485ccc197a08bd0b2e87974640a088b0ba585eec7b5e1fb1057182064ba5143298f7e9f4a62d2636aaae94c5fcc4efe09a8a694c2f6c3fb6083b3294c222c3d16) (ReplayFast.packedGroup 6 0xadb052587f2c2eda6f54a0dac5ccc153a6ab505ed9b154111622451c91828ec3ef638ed3b4a5aad62e660a9d221a95a52a56b080106808220457721fdb0f458292c3f961fe122fc592d6199e4ae4a25aca8e4dae178b58f6c83602b16b6e353f1a984d4816a50b586f292b92c16b35c92602502d618fe7f35846f92d52be6b0abd0b99822743cba0bf115dc8d214c9d20bdb0bed87f6c11160a8b0f45830ac2eb60a3b0fbd82b6c14961fcb0bb68c5142fda6f5505fe8279462ee0d733f6a584d61a9e17cf22ea5f8d6187e0bff22ea5b8d6157a1733058e9e0d42fca5a65040082af4f86a1fc325728216418b244250fbc5f0d610021733202a822ccf4aa0d01044091952886b08b33d2a5e0d6157a173332ea825e42cfe0ccf0f2e82fc457723485327482f6c2fb61fdb044582a2c3d160c2b0bad828ec15b60a4b0fe585db4fb726f5505f6827941c066be53f6a597562cfe7414a2eac5ccce52a1eb304599e554199e4cd504f29fb5283ab17fb210c5fb56157a089d0f2e82fc457720bdb0bed8222c1516175b056d859ec2eda7db905f68380c19257cd585ed973562eda088b0bad5335657720bdb0bed87f6c11160a8b0f4587c2c1856175b056d8292c3f96176d1e759bd561002089d0f2e82fc481522a4f05f68330412421fe0a5aac317c1b5e0acf049f824dc141e0a7f0f3f897b43ea626ed109d8bf6c82297955840082af4153a17e53d2a8216418b20d010440919543f861f79257882eac663208bca32add65457717a558be485cccd8aa08bd065e9baa4101608e918508ea643d696c558b9982f6c3fb6083b044587a2c13160a3b0bbd831ec61420bd306f982b8a80ab1733054e85f9472466b952b4a82f6c11160a3b0fbd8c284ed296b9584008340411027595065e889141116084b05e5936563fc23a44bacac2f6c3fb6088b0f458372c14961fcb04c487f84199151958fe187de413560bab044587a2c3fb651f0bb4ad67a43f6556958b9982a742fca3923065e9881416ba33d8b94ac2af42e6655e52d3282af42e6664152a4a85e64b0295495860085af42e667415049f9945410821ed712f6822743cba0bf115dc87b143ea60bdb0bed8bf6c4276088b05458d4641bf2175b0fbd82b6c14f2176d0fd987bf42fda0a390f8982b5aca2b26ed062f87d4c5fb60a0f055e85ccc4bda66152c0a50456180216bd0f628d4649c2b0df9053c831e441596615840082af410b216593fc287b1417e22bb91f3c85f6c189e0a8b04f282bac1249741586d78333cebc96415855e85ccc185e5815844e8797417e22bb9327482f6c2fb6088b054585d6c14761f7b056d85db43f6617ed0b899af961ae671650f3e5cf963c8e0ca7111758f963ef60cfb044587a2c19d61f6b1c815d7961bca6ae4aaf2c7f242d7a1f330ff18204c18261fb70f47933943cbd61e58b9987ecc3ef60cfb044587a2c2f76093b1e4c9a1242dc66a713a185ab961b5e4ae591758aee2e5cb4e25049a85cd42fca0de53bb295d94d1c94ce5849987c5c140e1e470653859a43faa287cb472c2004157a6965062c82964177a087d3dc287e3adecb16bd0f4990ca2eecb45652bb2c32743dc24d64a3b2c266c12997b658fe48791c198e0b190b345cd961b8e1fc7050387c1c3d2e0a971ee4828ca9acb2bb9040090594110256f8a2b2c2af4ccca087d34b2caee4113a4164b8b2c2af419c61e830b715059617b6083b04458262c3e160ccb10029a7e2cccb0abd0b9992994b4cb09e305f19f6e294cb0abd0b9997494177a486505ed85f6c1076088b05458262c3ef6224504fd831ec45061fb2a432c2af4ff4a3923226290fe415c57fa58be482d24a34a67a50fb4880e4448967a58f9e9669415c617bb0fdd821ec14f6088b054587a2c17161f0b061587b6c2e560a4b0565837744ad655f8acd2c2af41bfa0bfd153b8338aa34b17c9055e85cccb14a0b6305fe94a941116174b0f9d87bec10e255f90fb487cf4658a6324a952c5ccc3db61f7b112287ecc3e7a0cf306ee827ec418a0a8b0fa5957e2b14b54293b928222c3db60a3b0fbd889143e7a0ddd1ea28831450e577258be485ccc2e9617bb0438957e42dc61f69059187cf4c64b1fb306568cebc11f55d25855e8333c3cfa3e873a18828ec1c760b3b05ae8222c15160b8b05ed8276c1b161f3d10028f6bc1bb94e25840082af4dc0a1799042c8316414b216590f2b829dc1a9e0c2f0717824bc11020bbd043e9a0942dc217792212c2eac3d161fdb15dc5a096131e5785044e8e48c870a17333ba29131417b617db0fed820ec187656f9044582a2c3d16098b05c5821841836175b04dd87dec448a166b04fd832ec1996171b0bb687eccf0321e5505c787ad4158a6ec50b71835cc411d6ec5856182d8c18460cf32e828284c12260a63062785f54142a17d904d282fe41b8e0bc705038241c1a4e08a70be2904e2898b17c9065e822f4d40a1f691122823ec11160a8b0ba58276c2f620cad06ee5dd162f920ae3067182b0cda8a0cbd0fb4823a416ba0d5d112290d2411160a6b06825b5162e660bdb0bed87f6c187656f9044582a2c3d160b8b0430879ec3ef6166b057587f2c1976177b0b8d87eccf0320c230f2a835cc171e1eb506928374c158a0c4f0b2982e94142a17d906aa8269411920bf904f88371c178e0a0704838349c114e17c53c545fe1610aa0a55062782e3c158a52d8abc2c5ccc1166089d31c25ee1618c60a4504b58222c3e7617bb2d8258e16bb0a43858f7095be4f4095d858be485cccb90a5685065e822f43ed2080b0bf985b743d6a0e1b058d8222c1316094b04b58332c148a0cb10bd855a162fb6083b061d82a2c13160b8b0b95859ac2d760c7b0b8d9e064d6095c858be4838d42ed208e906b4832f452062a4f05ed87f6c1076088b0f458262c12960dcb0f75832ec199609890bd887e94ddf217932d82c308c15c56b058b9987ad43fe60ce30b51879441aba2484ae82c2d8c2cc60cf3042282b54122617b10b278313c3f2208150bec8355417f22cfb06e38933c1009))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0f458262c14760bab04cd831ec15c6087f04a69ce743c99545db44e99fb43dca0ae527ce561762e6609ab05d58222c3d161fdb043d832f4117a59f90b7153e769b3a17bb063d8a40c1116098b041d8f212d73b1f53062496272e73b0801055e895843f0616a10f3e8340c11f14d9d8b9982b8c2dc6419d051d824ecbc32088b0f4585fcc17b60cfb11da506762f92173333b4829742ee653ed045e918a4640a16fb044582e2c2d360d2b18d0826a414fe09370b4f8317c13d21edd0fa98312417321fbf2c4ed72b48659689d8be485ccc192a17290b59836cc157a781d057282e7c3ea60c490faf934a4117a0add131b8281c3f0e691d0bdd821ec11161e8b0f6d828ec13360ddd04a6879341a1a17f50f3e5a476157a0ae30b71968742d36088b0f6d828ec1bba17a30f3e8200c943a0b9904f887b22b43b2a5f305a8c682943b0abd0bad87b6c1476176d06ee8c6842f461e9b0f3e82a2c1806441d856d87fb2f03b3f371fbc8386c16360cbd045e8222c13160a5d0f6d831ecd7420ddd2bf6c5e8c15c567ed9fbc832f4117a1733385498794c6da3204a9f6c2004157a173305ed85f6c3fb6083b1fbc8b4e411160a8b0f458262c3dca0ae5240485aac2eb61f7b0f6582b6c17560c7b0f5e85db43f660ae30b718318c10060a030601823e43fda0879050083822b9db17c90714824a489d974ed8f3a88c3c79fa0e32a276c7974ced178ed8fa98312416c968ed84d582eac11161e8b0fbd87f6c10f66a0505715bdb6157a1fdb041d87a2c1316099b063d9dea2b6db0abd22e4879f415c62da9051d58db6111617f31cd05f5b6157a1733063e829f43dc609e306f182f8c2fc60bb30bd985edc191e168f0697830fc1b7e0bff0fff826f42f7a0cb30f5998334bc5a48ad0b4e966b42e2a17c932d687b9415ca099f0b2f9feb413520c2b05158222c1516169b05ed85eec13b6249f045e99f341bb97fad8f3482e643f921f33062487d4c3cba249f065e85f6c15160adb0bf6827c46c5e1ec90b4987e1c140e4dad8f2387a5ce5b22636b2d6c927c2cfe35ef2e40566b613d2249f0b8a9c8b43dca0ae504cf8597c2d7a1f53062482e64b95a75013a2c87e1c5b2e0a070f4985d9c19ce1efd0fb68350c12395cadae1c82844180e6c01050387e1c3d9144ad871a9e0c415c67c710b71522b610c2249f2ae685a742e2a7e2d0f859f4b411161ee5057282f6c133e165f045e87b7419fe1f53062482e64865b64413a2c5f4b62f921f0b06458222c15160bdb04f5822f43dba17e9067f934042cbe1f5306249fd42825b644106e45f8b6ebe2167eaf16c927cf45a08e50f728267c2d3a65f92c665e8b69b9a782d0b8a85a74e45b167f3e1687a2c2d16742cbe16c7f6c117a1edd36109e332e85b0bab04cd990b615f26dcd067c5e0b62e2a169d23e68222c19d6169b05ed82aec2f760cbd045e85b8c919a6c2133e6ca97c2cfd47cd8be487c2c185609a9296687a2c1756099b057c833e42cfe6dcdbef8820029b9b086122e6957362cfe7d4d3af8517362d3a1715256c8267c9d9a088b0f7582e644c7e165f0b6a99804163d4ecd867582f6c157617bb2160832f4571216e2b566c5f2417960bdb18bc54b362f920d1b0fed821ec197a0ae30b71823a4f8e21eb4b266dcb943cd268f4bc66c2e64ff0158cd8f7292b64133d48cda56c8267c85822b88b066c29bc1a2a23f7124f9ed32de9b474d11879dd361a8e0b070ff38cfda8e9b750119fb5ed36e31a558d0b4e92b64133e1ec5332658d363f0e364922a65f5362f921f0b0b458222c3d160bdb071590dc28a9b16bd0fc38291c2c8e24f7050387c1c190e1e970fe385a5c7b920bf906fc998a41a65664d9f8482fe41bf21759045c9d1344c7e544d0b2f833ac19ca16d5044587bac3f49744da50095136ea02263f13768597cbf6a0ce53e60827bae09b1ec5193091434be1a16871ba582fe41bf20a0704f782c7c11720c07208a8597c15aa6d8d04cf87e5419ca1eb5189487e92db1b0c011f1485af2eb1b08ad0626556362d3a48d8b2c6c9fa464c20d6d31f8566361a420d80b4c6c200416420a8cb8c6ccfdc1c460a2305f387f9c102e0a0705838321c2d0e1f870b638371c1a8e0887118787b148519528da86883002c51b4bc9040050a3618021fc90b4e9d66417920dc91ef889bdc18420d8906d08c8ec3e71488d841a879cae11b16bd228697c346a324c2906fc57c361b8e17c7050382c1c3c8e098710c151c362eaa1e72bd86c2f6c3fb6088b0f4587c2c185662a8b186c5f2418320be93218574366f920800b686c351c160e0d070ff3944e45d5d450d85f387f9cb21b0a07058385a1c1a8e2182a886c7f241ac60a3d0567824fc18fe09370507829fc11be0ccf0f3f963d4cbea17bf06ae942d41b5e73f50f628cfdc14461f6f05f385f9c3fce081705038241c160e0c870b4382d9c1ace0d1706a38319c110e1669151c85d34a2726cf505b687ac42fba63f506385cfd656f25af5065e58fd618020d630568835045e0e1e8d061a8258c10d965f5a37a836bc3d8a33f705f387f9c102e0a0705838321c2d0e0d4704438a8e4a27232612f9a87efa8deb09793a0a5ebd6980a0ae2ad7acd10416a20aa30bdd9332411161f0b0bcd8d39c16996cf5860085b141ae20971056882ac41a8178f5b9f287f22b1eb17e520da5a3d6e0ea08e5040082af4b2ea0a9d2bba8216418b20e2f28ca9edd2aeeb0abd0b999699483697b75840082af410b21659068082204131e0a150627837c410aa0925057582a2c189617cb0bed93652b2eb687528ba82c54131e5db4a8bad2b9410020abd042c831642cb2087d048a83054189e164f042a8fe3c19d60aeb044582a2c3dd61e7b06d58246c2fb617790f5a87b54448a0853065e8252418c96875855e969942e657075855e85cccb16a16e52d3291ed2bf6b0c010b5e8d4641bf208390fec8d8a28f6b64b5295a976d2b76b0abd0b99822cc3daa16dd1487908641bfa3e86aedacaee4690a0bdb0bed87f6c11160a8b0f45830ac2eb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8bc71c5af417f20df91f3c828e414f22148b071d8a3457ed40e386e39cd94140e5f02b7b1c5cccb3d25ae90fd985c8c17465b6cbdb1c2f6c1076088b04c5831ec15c65ae90b7150d8e157a4d29045e989a464094d63ab1c85f22eac709792ab1dfcf4163a59630b8e87d7ab2c7369738b185c7410fd7163b2419058c2e3a0c7ea0b1d520ced8608e50f7282b94b6462cf72e315998e18021fc906038791c198e78f506a0859a4174217a10fea898e2b8c75ec32dd19a48a98c748630fc38211c140e0907069398ff4114e3d36a431c7b24179217890424970e41a225843060385c1c16aa0a070f8387c9c2e4e2d36add1d9f0c91526ec32a9193a8c3cea0bb511878791c128e0a0704838285c3e2e0aa70b5e8358c18921f530fb29d3b41a660b430f498248abd4716bd0fbe985c29d4756a30b8e879faad470c490fa993b0c2e3a0a7f322087b241b920d0939fe85a4c3e4a41fd3bfe5b28e3f920c490fa99ec8c19ce0ae70b738281c120e0c870fc387c5c128e09970b5387b247b920d090719859a43e4a1fd53c765ec8e18922098ad91c5f24b8462b791cec826a413d25ec333e1922a417326ec332919548e2e3a169eb291dd70cb246171d0bdf5648e924669238b8e8317a9247171d053f831243ea66b9d2e56837243f7e1f8704238b65c3dba0a07048385a4c3e7a70fd04638317413a20b55068487ba2b84717c937e1826a418560e2b06958222c3d160b8b0bdd824ec2df60ae30b719bb84ff870abd128285ccadf8709e92f61922a48f8667c38b8e824da8f876ec33ae19aa0c2e3a17bf062f85a7c1ba20b990b6283124b95a6a493a2c5d70e2d7a1f330ff18204c3efa1e5f06cf97d74e9da0c492e569d162838717a3068682ab2bd87171d046f5bb0e2e3a093ea761c5c743f7d76c3840085f24157a3f7938c192a0c13527b43044e93d0c98861f3d060c95e843d16168b04e582eac13361f5b0b6d824ec15f20cf92a308590c1b7216b906c082f047082081ea7a1d879417aa09dd25849de24f4857b43855e85ccc6a6e63433e90822ccb7056343840082af43d7a6849044587c2c2f360b4d28a1838f4988661e505ea9e90ce2870ba305715450e3e7a3205285e8228c3d164cc905d582be419f216c106dc83602f4870abd0bdd821ecc222088b0f4582e8c2ff60bab06058290c19f14c438b99822cc2ee608f322568af242dc5584386008d8043f9148438f239fe0c140e0ad10b43835c2ff070c010f238351c140e0b070b438341c12e216b106a056e0e17aa09dd3d08879f4be222959051d50e0e1212394ebec1c2be419f216d9056c8eba2eb071fc90b4387a1c140e09070f238249c4c921668b8c1c5ccc8bfa34b9057c8222c19b217bb342482b8c2dc6344106519d0c43fe666a0b541c5c743edd4a838615834ac11160b8b0bdd85bec15c66abd0b715320e2d8a1ed106425520e2e3a0aceb241c5f2410521e692b3e823943dca0ae50b8e831fc159e0a0f238157c0e2d7a1f3305f387a5c3dfa09930f3951c0e18021fc90b5e9e80c15ea1ef5051b85d7c2d7e0bbf054f8217c18921f53048e8339c15ce16e705038241c190e1f870f8b8251c132e16a70b3488c3c7b921fd50f64838cc3e4a0b64bd01c79fcd806169eb501c2ed4461e094706a38241c160e0aa7059388e7ad80708df35fe87a4c2d260a7f049b8317c83fa1f5306249c3f4140e1f87050b9eff43d920dc90f929dff616ca0aa704838381cb8717bfd8b5e8358cc3f96bfd849b829fce7fb0c5f0fa993bf2c7fb1f33060387a5c9afa5c39398c85d5448f62d96b2fec5e6c169945fd84d582eac11161e8b051d87dec10f62ad8b0fec79d4c9f941fd8fe487ccc3faa08351dc753bf6e9da2d97257e8281c3e2e0e33063a83124c1f94afd860087f24180e1e47065394a342cd21fd505c487d948ce26d7cb27ec8c3c84b2094704918241c16863f06b87ec7f249b5a1f32b07ec30045b2e74ed06e4919c486fa0a070f8b838cc2f6a16751ee48ec8c1b2e1f650583826845bdd437d86008301cf1ea6d7d84d0835029afb1fc90f238349c2cd2230f0be285e245e9e16a4a4bec389c124e0a0704838791c3d0e44b4af3ec2af42d461e7d1ec482aeaacfb3f790f2488dac2f920abd0b99838f4977a08b30bf98202c15c617bb0fdd821ec18f6088b054587a2c1316175b1a5c82aac15b6167b05d582c6c2eda0af90f5a821541ad21f1d2dde8340c1206081caddecf9bc1926081ca5dec2af4c3ca6d8934248222c3e160c2b060d87b6c3ef671bd05718210c19f20bab0f458346c897971bd8fdd821ec18f60a8b0f458262c2e560bab058d82be419f217330fd9879549e116abd855e85ccc13566849057c8280ca97a08b30ff985fccbe225508aa5ec5ccce5121fb2a25ec28ec628a48bd260287cf2917b17c92e0285ccaa17b17c9190283064af417f3d840082af4d67a0859062c8253c179e08f93d9eda3b4b0b95b3d8fea82c62d67b5ced0b8a91d742d3a713cb19ec30043f9217e70ff38205c120e0b07064382b1c1a8e08870b34835043faa7600b89edb8f43d3a1fcf06ef822fc1bfe765cb71ed98f41abe09df041f9a272cc7b1fc90b5e87ccccfda1ee5057292f742f3a1f9d0b5b820bc197e1eff0bff87a7c14be1f5306248387419ce0ae70b738281c120e0c870fc387c5c1c0e17e70b5390b743cea0bb507199a1643eca1e933ea052f76180216bd06b19477412b20b590ba7828bc165e177d067e8293c3c9e1f53062485d94194e615d0553547763f921f333e6e96d74132a0d950beb85d7c2f3e78ed06248329c154e0a07048387e1c1c0e0b99216ed70e41b917cdd8b5e87ccc1ac60afd0ff18204c14e61fb706be87df41b3e74ed2fae9d164aa720923271c8285abebb0a470b2387c1c190e09170b4b985c28ebb0df70b87941a2b6bb0c010b5e8358cecba0af50f7a8357c117e16bf05be823f4cfda1ee5057282a7c10be1f5306248247419ce0ae730aec281c120e0a170f8b8265c12467258bb2ec7924a8ba3c2105ed87f6c1076) (ReplayFast.packedGroup 6 0x84906a082424184216690f2382d1c670e0a070f8385a1c1c4e16670f738299c64c21f4d3db85ab2e15867df8a565c5c64116a0ab516ec830ac1c560d2b044587a2c17160cab04d5833ac2d3617bb0b45824ec2df64f4b056182b8c2dc67fc3362587cba9e97674b18a28f264e671674bb125859bc175e17af0637835b4ba964b3931a5c2b8c2dc67fc30f975752e2e2a6b592aa59cce473b1554b855e85cbc1ba216c5399c836bc1ae20ae30b7185c742d0e098718d08281c160e1e9706238325c7b920bc90599827c41426172505018dabac4973c99057185b8cff866c4bba259d7c4103d744b855e82be480923bb8a225c5e24b085784b8b2a91062b0970c7b158c8ee4a909763390be18270c13ba7430a025dfc2c3ede0c7f053f8283c127e1e7f05678237c126e1ec5058a9b434871651390b4e89bb28717374b30455f62ef8a633f6aec5c7dbc18fe0a7f0507824fc3cfe0acf046f824dc2d8a7f0b058a8cfdc14466d0d05f387f9c102e0a0705838321c2d0e0e2706138221c100a513936458e60c2f7e1fbf1b258889c5f156c8b8be487f241aba2cf704d487efc13d216690faa9320c4fb616b11aa45822e661e3e8534f15fc2e1b5e5f0b9e829558ade171733398598c2c158624390bdd8222c3ef61fb30631938cae6170c9d36dc951cac617089d3cf9978cc14ba08010be482af42e6664e91bfc8338c4872716506318298c5fb21fb306e185ff42f860bfd0ffe87dec11f60cfb0b7d8222c15161e8b05c58592c14d60cdb05ed87e2c13d60a9b04ed825ec3eb6093b0695822f410a6176d04d49a9a4111a1fed0bf485fc43fe21f5106c085c14110a0b851a2687a84ede60861063f829fc141e09370f3f8237ce67217bf0fdf8317c2d3e093f056790c4af3e717c90b9987c8c5fb240b33379827541baa1fb30b7d82e2c1a564cd2bb79c3054162a0caeb379c2af4b2e67cf3045e9786417b62b790f3e8222c83aa4f72be79dd3cc73b20ae32dd98e48ae9e70801055e93dccb76616dd0515838ac15161e8b06a5835ac12761e7d05c19e5cc12894f73840082af42e661fb33a18823ec15f616fb06c182e0c1516098b05c58352c1ad60d5b0ffd8316c1a5609453e699e5ce1c421f30acb9c5f24157a17330414929cc11160bdb0bdd822f44872081904ee87ecce86208fb05c182a2c1ad60944a539c2af42e660a3b0fbd85fec640a1e7d0fd9822f484322b78aa39d93a448716473844588b2288e7173305ed820ec1116098b0fbd831ec97661fb2a039c2f6c3fb6083b044587a2c13161f0b0fe58332c400a6bd2add9c5f2413ba4cd2a5d9c5d1418c60ae2a9d9c389c124e0a0704838301c17ce0bc7289c97ed2ab676d0d151c596ce3e8a6818a2d9c5ccc11660df3057187d8c3e8a16a2a8d9c37d4189961b38be482af42e661f0b064585a2c11160a8b0f4585a6c17b60abb0bdd82a6c1c560cfb065e822f43ec617730fd9827742dba09a906ae85a8c3d7a0c033459da634189948b3840082af416ea17750626502ce89a608e5065a824d42e6a0de50bf2827942dca4633399982b0c9c654b3384ae887f2e6677d3305af8237cec665532be99c2ec4aa660c7f2a9985a7496a95533b2748ea14661e2bb905718222c2c960a6b0b4d8abacda266c1936dc578ce2f9208293266538cec9d20ae2bb19d7ca43d860bc33e89518ce157a0bdb0fed820ec11161e8b04c5830ac12d6179b04ad828ec2ff6099b065d831ec15c60ce30561837f4c0661fbd36898308ac0670801055e9df4c18b20a59052287e3aefa70abd36dc879f42d060d833e699f74ad7a708010be49a7e4abf2087120fc826a2fba7093f0f3f829fc159e08df0507831fc126e73390b4f8317c3f7e1ec50fa985af495a6513906038341c110e0a0705838321c3e2e0d97040b8f724b1514ad3b8469e38c2f7e40e304f98b4b2f9a717c93a6987b7499a764cd04d45d34e155a42191bde8353289a778133ec9838fc199e6f9330695c34e2e8a1f8ea869c37543d6960d3849f879fc14fe0acf06678237c141e0c7f049b87efce8a60daf0f62820043e660b153d868ea146ff2330f045e8222c2f7e0bcb356682b2419924d630ff885fc44efe169f06c0827cc15120c5f0fa99f14c67ee4313289c8301c1a0e0a07058387c5c1b2e3dc90f3985a4c14657c53840b91434190e0887289c5d14ea7264f932f0c5914e2e660bdb0fed8222c3d161f7b0bbd87ecc17e60bd2a029c23346c961fd11da15be4ef61a3e84a7c9c2314a7263f79051d824ec11161e8b05e5838ac9ac57393985082f4aa727097904628f264aac57d93840098a4c18560a2b07158222c15161e8b05e585a6c17b60a9b0b4582b2419926d13065e91a4cdb72094d0f268370415420d80a349c2004157a0881043e8fa14151a09ed052658a4e10020abd2b099b44cba260c59052c9fc4cf1265892a249c231488257893a1548cbe2b12717c904d49ab342fd2088b06649b2a43f957f13845e990c417b61fdb044587a2c12d61fcb056482fc42f9209a93186837a41a8a1f8ea189c7b14e1197d138662973e2ba2765133b095b44e10020abd05ba85dd414996513855e85cccdb72094d057187d8c3e8a0c033d86832f49ac61ecd0bb997fc42f957613bd86822f2ac27099b06cd87a2c13161fdb041597f8a942775f132095c84e138a17a4a909db5c41ba21eb104029610c5a321f5526418268c2e7164138f369104e10467562bc09c5eec10f60c7b044587a2c13160c2b0fe5820ecbfc74d63045e5bf8e104675f13a165df8e1bf26d8d05fc59f8e180e590d06835ef8e3d1616eaadf1d8a34abf16be38b438dd2ce7c70a0705f38cfdac7c708010be482af42d020c910548879f4e19217b0b2f1c2af42e7e3c21184c879f2d3c739830fdf5278e2f92095d06ae9878ee86209dd04d45fb8e1356169b32165bb8e1b1675f0a771c2a647e6e55632b388386a8dc73f372ab18386cd5c73def3af852b8e1116169b2d0e54b8e100616e2b171c30042d7a1e4706a38281c160e0dc7068387f9c9c2a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55e905715ac1e2cba7cd5065e5cc1e2eb6176ca983c20041b0208b10fa082b0410e16d07840085ccc2cba0cbd148182f6c2fb61fdb0b7182b8c11160a8b0f4582c8c1ae60a3b044d82b6c1336456906f687d0414197a078b99913ec11161f7b3a0385974197a29030bed85b8c15160d7318a75d01ef00e0c7b14818262cf8517807855e85b8c15c646290bed9202415160c03040191072bff708010be49af6c2ee21f710478833c43e1e0a8f048087c0418520d290607835dc2e3a673b0b8c8326415320b35045a82ad42d8a1715237d82974ba363a4f0b9e8336c15b6088b054587b6c14761f7b0fdd926ea8df7173307078374489f6088b0fbd983ec2fb6083b05458262c15b60c7b0b719b9ece1f61fb2a27dc5ccc19b617bb3e1d85b8ce1f7165d06b985fb2c1f7173304a587eac12d60c9b0bcd8256c3db60a3b0f3d87dec2ff617f906a694aecc8f61fb3273d9b9ec10f61e8b05258266c17c2717b251d85b747b1e0c0b17fb85cc2e2f70abd043182e8c3cfa698d0bfa83132dcf74bb30bbb539ee157a627b0f4587aec10f616e3057185a8c634217f504019d102c4f70abd04cd825343c9a17f50f3e8590ce9521776b23dc2af42e6608b30b2e85cf4a37649bb0fdd821ec15161e8b055582bac15b60a4b05d58ecdc17da17ed047b85fd414260d550f3e82f646eee4dbb2f5d887dc3ced4dbb855e82f84171a33e90fbc85cc410861ead06ee526ee15c671bb98a293012a37708610f88879dcba765ebb8fdd821ec15161e8b055582bac15b60bab1d9b82fb415f217f51f3754aee6b5208f706aa992ec2cba0e130bf685f4c43920adab25dc5ccc3f6609f3245d93d24b87148bb8f999d164af321f870423879cc140e090706d18209c124e3f4eb39dde0eca4761e773a9d82f6c1076088b04c5828ec3ef60c7b2e9dc5b8c15c67fc30bbb5d4ee2e660cbd045e85974f876088b04a587eac12d61f7b0bfc8f43c8c521fb3057187eec14f60a8b05c58792c15960cd110ac928ee3e6235830bbb548ee158a0d150f88955aaf8770abd066d82aec2f7616e30b518200c18061fecbc1dc2974ba360cbcb41dd44e4110e0c87040b8cfdc4bd9403b8f4585a2cdfc55fdb8bdd824ec2df63144bbedc5c748db669ab11f798a32f7b737f92e8691b6ad7b74edb16ec8b1f418560e2b06958222c3d160b8b0bdd824ec2df616e318a29ff0c2e2a41db256587b143e22506b0f375076e157a61c90b9957b6e3f0e73e331a653b6ed5b608613ab19c4648db7171d3dd5934a4d3556adbac6d87dbc2e3a7bab34d582f6c1076088b04c5828ec3ef60c7b0b7182b8cff861e6eac6dd69ac14fe1e7f26b585c542d8a7f5aa06ddc0ac2dc57f5bbd8d85efc17320c010b5e87cccea026b9b222d85e2410926c01232d8791c1a8e0b470ba38281c160e1f07064382e1c1c4e0b170f8b8341c144e0b972435835047b920c211e9e823543ce609530699838cc2e060d92a32dc30043f92766b0b3487d542fa2090906a08301c1a0e0a07058385b1c1c4e0c2731158f4f288b71fc906e487e1c188e0a0705838791c3d2e098705d38f724f736097523cd859a42fa26a48a3cdd0a6c3f917b9b8fe491a6c3e656b9b8fe487ccc17921f8704238311c140e090705838301c3c8e0d27043387a5c118e092704538799c13ce171704c382e9c7b9239830fdf87d34a056649b254d91a6e136a08d50faa9cb646b3d4a9b8fe4825d4f9361669214dc24646c957c9b8be887ba418ba175d0f9e82b74509d649b860087f242d7a17890424831242cd20d410be287d542fa21ee923b89d3c42eba1efd06c982d4c5b2d7b1b84668297459ee1fbf05cc9746cc6371f3d056e9d404e2355d1b855e85ccc17b6083b04458262c14761f7b063d85b8cc3920ae2b88dc3004b9d6401b05e487e1c108e0c4705038241c160e0c07041385d9c19ce092704f38261c3eda541b0f5885e2418e20a1d056887a341a81541b8fe487ccc147a16690faa87b44615e08050fae85bcc5a31401ba7f585e2410926c0120f553fae180216bd051e837246b3e1f870423826d42f6a0a0704838301c2ece0ce7131b8a13c13ce17970fb682d4c143a1efd0f4682a4c3d460d410f798242411b941eb860087f242f1208493b35859a43eaa090906a08301c1a0e0a07058385b1c1c4e0c2731158201499055ceb860087ccc3c8e094706a382d1c2e8e484305038241c160e1f07064385a1c3f0e0e2705738341c3ece0a2705cb8372417921f6d0424835043f820c21063882eb4100a0c1d06428254c5bbd4d6b868a82b14aad7416b1cd788c3a8ad70cbd148182f6c2dc60ae30445828ec3ef66f62a0b5ce6bcfcd7474d31a6837241792766b860087f242f120849137693802b4d7171d39d59eeacd3560bdb041d940ac1116098b051d87dec18f616e305719ff0c9f560d150f62941aa90d717d105e885c22a0d70b99068f85c7cd7c60c1f19308287a9f5753ab0b3782e642d8a171535d55eeae14ba290339e45aeae175e0dd121d55ceae12f24c2aa9d5c29fc98560c6ea1d5df2ac1b5e171d34d582f6c1076088b04c5828ec3ef60c7b31a55a6ae157a08bd065e859743cba436319028222c2d360abb0bdd85b8c15c616a3231487af4180608fb062682a2c115a0a9b34c65f2ae180255633a159a9241b920bc93e15944ace8b20c490bc4821242d3e69712a95835b43f7e7b2b06a08301cf4920a070fe885a1c18e17b2b8fe482d04121216690f238281c2d0e0c7117c58889c2cba0c553aa487cf2aa570c010fe4835c47282168706a08281c12122b0ea895c20eca056098b0fdf831ec1ada326133f185b8c90861e8706919d664120e1ec7311585e24eb05622b86009df2c2d797c2b860087f244dda79caa615d558ce857171d250987c2c2d1661b3044587a2c17b655e8b815dff0c15c5502b85ed820ec1116098b051d87dec18f63144bbe5c220c18421738b3e5c2b0c9796733906d785c7487d14bcb860087f2410460a7f0f3f87dbc2e2a16c506e889bb4d4920dc905e49e72e2f12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165d04458ee8c1936179b04ad87dec2ff61fe906a687ecc10c60c0b05568310c9c0942b786b88261c160e0c4705e4837241092552ab25bc30043d8a5edb19fb82f241b9226ed21c1542de59ee0aa31a2082974f07617bb0fdd9955c3e7957378567994dace6f16e30f9185b8c15c60ca3043185e8ce8615337aa9b85f22c66f1fc90f2385d9c19ce16690fb69b8daea6f0b8904b2554def1ae3d82b29bc24dc141e7937863f904dab26f1f8905c49610a926f0b870fc385c2417916137931882b8a826f08df05cc824fcec6d6e37868c85e2414397637840085f243f9256970f3f829fcb6ae17bf0b8a9855cea02585706b687efca05633f706d79d58ccfae1f872d4b8281c73b23f850f2398f5c2cd27f9704f485e241b0209a904a882954b5ad67d786e49d164189248170b4f9a5c416826a17276d58f5e2f921fc90b5e8791c2ece0ce70f4b859a413d2178906e48211cb52e09071cec85e5c13521e5d0f9e82b744c6e09430f7e8cb8c16060c7106169135ab5af08010b99836bceac61f410f2e87cf419d20add0b6e82cac509e088b04b988c0a89af3dc93fab5e35e157a0cbd2c2582d742dc60ae3111387c8c7bc17f578f2e87db43e7a0add070e9ed94509e1fd304da87bcab6af17c92e8d8b3dc9db6783b052e82a8c688270170f9e85eec3f76082932abc222c151632050bcd8596c13f6165505a68c8dac2af17bf0b8a9615cd72e1fc905a085b441ae20a710f6285b141b5e1f6f3ab19ba5cff2e1fbf0f58859a43c8e0a070fc383724e8b20c490b4f9a5c4d42d58578fe485a1c130e0a0705838791c188e2844bfcbc5b143ede081f121c8298c2f76088b0bcd8256cb72f0d4d11bb5ae5e180217c90fe49205c1b921f87062396a5c140e0b0715bc8e764180e1e4704c3835042cd2234104f482ac41b6a09a93db282b7446d56e978400836044b1217e0ab4bc29fc3cfe17153a809ca5ab52f1f6f0b6283744d4917297a76d8ade473b217c90fe485af495b2263f0b4f8317c19ca1f95338b87bf4670e0b530b34827a42f1209a906e4879743f0e1f3d050382b744c6d67178b5e825f413fa5d1706d787b147e125edb137b90c5e1b920e39240b5745e10020abd3ab187d64b7ce6a1704dc82d043e821e7d240b828ec1b92088b127b833ac14261724b70bc2af42e661e7d3a1898db414754617870a82d54a3920bc8b50bc20047f0a598d2df35485eb7ce09b933f35085e18020d412c218381c3d6217dd102d5505e180216bd0f4685a346291581784309d58ce231481784249112ae02f17c91cec8d104154609a90bdd8357416a2088b32fe93322cfcf45fd0fac89d3c97cd5be7a2fe87d643ef14be784008d10415461f590fca8c3a43f7617411d8c5379e113a46e6baf3c7c2c2d160d8b044587a2c17167f86b4f3c7c2c2d160d8b044587a2c171617bb2f73c33ec167616e320ed82b8aadcf0e1b11bc82c6a8dcf7b3d3c1d9b59c56f239d9065e822f47f0a636725b3829fc86ce6b67050787b14126e093f0567831fc11be1e7f0bdf87efc162a7c5319fb93d9c2d3a683aa7b3d9f8cbe1a4115062f8207c2dca70a937855ad9e88ce7366a5b3c8014a85173678f9785974de156367ae86984e286cf17c90f6e9819c13516d67bded87dbc159e766735148dfe42dc60ae30fbb87e8c82ce0cbd0b2e9e19a82cf0abd05ed911cc11160b231ed45d99eccce1f4f39935999ec8ce1e5739935e99e2d7a16710b438261c140e0b0704b382f9c2f8e33f706fc8b12c2e8608c30fd65919e2d8a7da6a233cd214be157867865e918a42df60b8b06959762c809560678be4820a43cd2510d2f195be9e17b62b4f20395de9e17b617bb2dd3832f28f4f6be32ad98c982b74f17330b7182b8c2ee65ea6a9d3daf8cab6632610fdf5f69e10020abd39938216418b20a5906a785f3c185e092f0b6796c9cf54e0979359c82e64fd4f39af235357a9e86921733045985fcc901208bcb353c8c3c8d4f169d3f355ea9e131e7f3d0fbc82184126a1ee505728313c2c9e0d550f9982e641ba21f8f16888298c139e32610b4387a1c1b0e0a07048387c1c104e1e97049385e9c100a3dc90f42825d41b46488cad93c23941a2a1f7904c75cc9e2d3a5526a993c7f243e6609b50faa823542cd21e73041e8342aaa4f0c010fe49309c8f8e099106c882e442f0217a90fab85c549c4e0861236d824da9c4f6a290b718348c173216c5063887a1c130e0907058385e1c124e0c470f4282f241aaa1708a613c30043f920e4104a082bc42de20c6905348223c3d1e0b770b8a95f1c139277c704bb9ceac141d77c7856297b6aaf8f0861236d8283a8f8f41c73463820bc197e1eff0bff85bbc12fe17152ae3821848db60c7ea6e3da8a4898e0ae2aae3c2e642d8a0dd1063f9ceacd356086f28159af8cf18e1f7ea0e3c7f243e661e9505ca85d3c2ebe17df051f82b7c1ade1715351485b8c1a4616c506e887a1411be0e2739d58281c2d5e0be719fb94eca898f77db3bc35e31e1ada0d70ac63c7c442d5d68c7860085af4928e0cf50b7a834fc2ede5947056287c44127e0b9906e89f51a8e8f0d710f438241c3cce0e2d05168348c18ba29030b715f51ed45269ab0b71940ac1a460b3f06b6835c487e20e2caca3c26bce756093ea4a3c30042d7a6bdb0f2c825641ab21ecf0bc79411c2e2a1fc905cc85b141ba248470b7c8371c178e17c70fe38281c120e0b070f838791c124e098705238d92c190a0dc9070c90822908f0d8f39d582b3aa08f08613ab19011e3e220d8ebfc3c5eec19f60b3b18a253e1e138a2cb6bbc3df21c2f9217330b2e87974830e46290fd982f6c1076502b223985fcc3fe6088b04c59f3543e16094b061587cac19967a0704d498fa41432083129835061e100217c90fbd85bec11160b8b0b2585d2c17b60d2b045e97ca4fe0e09a93d03820643e822298be43db21cc10e7a06b643d821c197a290305ed85f6c2dc6088b054587dec15b66d07323494022c10f6b073e6a9fc1e197a08bd0f2e8c8142eda088b0fad85eec3d16) (ReplayFast.packedGroup 6 0x1ecf0b369ceacae6d4f9f86b68e6a2ef3f2dd90615838ac1a56088b0f4582e2c2f76093b0b7d9a67cae3e178f3ccf87b3cb63e0dd11e1c8348c8e3e16e2bccfc59b4f65e2c7cb4cfc7f241b52619f338f85e3ac33f1f330f6898c7c3eaa17b506428389c124e0a07048387a9c108e089706998282cb9de0dc90f32828d2f93f0a6d3af39a27c5bb20c2b0715834ac11161e8b05c597f6ad13f4a1305675227e2d8a771f0bc75427e3d6a16552a8f5027e3f921f33369782e24771d4f1f865c9efbaee3f7b1f2b8fcb764ce3f39d9238fc79b4159d7b1fb79782b3ab63f1fc90713925f4140e1eb1158758c7e3eaa4c8307139a744124d6d1f8b8a82e64c75e791eaa8fc33641c0a2fd904715e47e3c9262ef2e77987bcd0de1f19059a822d45bb20c2b0515838ac1256088b054587a2c131609ab0535833ac1a960d6b0b4587dac18d6441f2a578293cc95e178f0faa971ba883f77ef0fe2992bc926e17f905039aabc3c9e084f065c8978419f2527706225dfbe149e45af0f279a5bcf7df0c2b0515838ac11160a8b0f45826ac13d6168b0fb58271492dd4def840087dec19f663e5044587a2c141209ab0b459b322e3df176b0f759c84ac3df0a9904b69d58c480a1f0b0b458362c11161e8b05c585eec19f60b3b057185b8cff86084eb177c3354136a70ef2e77c2184ee5e0acf16ec879b42e3a0c2b07158222c3d16168b3f715c3be1762686f045a8b76418560a2b0715824ac1a56088b054587a2c13160b8b04d5829ac19d60d6b04f585a2c3ed60c6b0b7d971bcbcde1fc53157827143c9e496f34b7c32e4109d496f8400833e4425e17a53af882484dd2d5e6f8fe485ccc149e493732578281c2ff21e472dd7859a412e61fd50fd98793c109e0cb91f0e571be1ac654af0527992bc2f1e4c8304938241c1c2e0922b437d1ebc159d486f870d8246c1a36088b054587a2c3e161fab0bb5859ac15d60bab325751ebe3cda6f2f39d556ebe3f921f330f2387a5cc6921668b1d7c2ad43dca0ae505278793cee5e54af22d7996be136a62aea2d7c7f243e666aaf050387e1c3e4e0dc905c4859a4128e174704838321c154e0b9706b287f4c1aa6470d05525aabe3f921e4706539d4dc2cd162af8fe487f5483fa16690b498791cd8520aa4aa57c34248c2d64af840087d643ef2274f057c836043e8217413d07834141b8a0cb90ffc5bcbe3cda3f8525095dcbe10c26413056759cbe15aa0cb911cc5ecbe83b616e2ad97cf2641bca7453059d893a47a09632f8f368378489257d2f8b3f879b4fad96d2f85858354c1a65752f8bee9ed92aa5f310f0b99594be10461eaf058a978bce85e7e2f371782dbc158a234b33535f8be2e8a17eeaf17c5c74cf9d6e2fba1785a742e3a4ad9246c8327c4c7e1f9f0bf782b544c1e0e1b0b8d8222c17160c3b065e886141179742f8b4e9ab2aa85f0c010b5e91534fcd60bc906e48791c128e338704248281c120e097d06a08371c138e0c211a4c59f3e15323482a3e7c5f24d5ee75011f8493fdc989e0ac323279973c3e1e0a8f0614834a4c672624f0f3b5973ee39e092f0f3f82bfc7c9e60c924a75c73edd9e66cf0fdf823fc1046624f0bd75bb3e185e0ccf04119893c131d66cfb567829fc8eee60c939bb5ab3ee59e624f25655cb3e929e1733131f9a56418be169f0fca9fd3c919e1fb30651859743e262a7711c18338a919f1f7b04458386cc19f260f056a8207afe9f16dd043187b544c1e0e1b04458326c2f36095b0bfd8353484324e04b9a7c5cccb29e5d4f045e8d814f29d5d4f8b9982f6c5a72088b0fbd85fecb76a1fb2bca7d363c2f91594f86518597460ed494f8b9985c747c9e0a3b049d9786411161e8b0b6e82f6c19f62d430fd95193e2f921eb705db828a41652633906ab9893ec96e7e6b2f6d82fe4862e3386a627c20042f92484f054083244152216910f489f5da909f0801055e9963c10b20a59043b8273cef1e369723c75de3e116a2dd935bb8f8c28f1f17c90b999a8a42dc60ae32dbb8328c10c61fb30fbd8222c17b64d8f865e822f43cba3298b2c7c20042f9239d91fc28ade4c81e17710fb8823c419e21f0f05478243cce6e17bb0fdd8222c15161eeb051d87dec15d60adb060785c74981e0b35045a82ad418021fc92d078cfdc3cee7a0f047b95e64e8b23dc90fc38211c188e0a07048382c1c180e1e47065387e9c2ece08c704c382e9c3eda710f0b349e43c18e216d106a09943c15ee388f0fd09b28aca1f17a5065c85ddaf21f16bd055898cdc1a860d8cb887c7ccc13a20b55068487ba412ea0c5d0bae85fb43ce60a13041a9318af41f1f5904925683e157a6959131f823dc15ee0b25043285e9411260a430f3e5303e197a08bd0b2e8f43ac81f2dd934079803cdfee0afeb407c7f24826e0da90f349b1dac01f4a132ffb9bfdc11fd5ff7adfb9bfde2e3a5336a7fbc7f241ada32612c2b836a413a242b6adfbc20042f920abd0b5e85c74197a08bd3514859743cba16e30571826a4640a1f2322e4827a4111616830fc185a6c3dfa0c4d0ffa83604144227e9215b835b42f5e64b7137b838e4b0856af78fe48375c13ee0d4f0fd4993dc73b22dd93c9b85c74d452243905f7593de2f921733046f8f93c2e3a0a3b049d9786411161e8b05ed838ac19f62dd9065e859743cba3404a3bbc2afc7c9e0a7eadbbc5b8cd6ef0ca3134b52ddeeb1a08bcb9bbc2b0c10460c6f27cc8c5d2faef1737339b85eec3f76088b05458f63c2cd60ca30b2a87c12d2ef75e72761525de18fe727720bb85c74e64d41778b8e9a8a44872091eb73bc7d4c18920dc9070e8b3ac3f0d46778b458362cfd921e8b05c597b9ae4ef171d3dd5549def2e60800b13bc295444f142778be4942dc10527016b63bc5f2456f239d904d495b9c159e1715285b829fc127e1e7f3a80992dc1b5e59b70fdf8207c487209d50bdd8222c3ef663b70f5a87b9415ca169f35ce8317ac76f17330f9987e542caa169f0fd983424af326b9d04f99016498c559b78be482af42e6667371efb87b742f76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb063d8222c1516098b064d828ec3ef617fb056d820ec3f660bed38bda1d04981e0a8cc260c59742e260b230bf685b8c4c620adad460c5ccc116a08f3065e7c3061a1a0ddcd860c5e8c9809d0c18b9985a6c1336088b0f4587f6c10f616e35ba085dcc2e79ef4185ed8276c127616fb24dd85cf36e831edb051d87dec9375e741868182f841299c741ec40837730e830b35049e8302b7683099b345976d061be617833a187ad0611161e8b0f859bf8b16831ec559a07cd06ebe2642cd9a0c7c441a2a3fc8c9a0c2e649fede341851d82cec11160b8b06c59fb8b7a830e1b068d994a41635ed418bdd913ec15c667377aa0d18a411f6d54185458276c9809e5418546831334a830abd44c0b0504196a0ae30b719ed8c8ad65ae934d58222c3e46169b06bd917242f061f8365c070507e70208bd2f0c82f6c2fb61fdb044582a2c3d161f7b0b5d85ded6b01d641840082af42e66ab810f9aa9104117a5e1905ed85f6c3fb6088b054587a2c3e16179b04ad85d6c15b6099b06a685db483868f810f3e87eccaa5e17f5043182c34129a1f6306c08200c3e821fecd220c20042e6616dd0f6e87eccfa9a75710b2ea3e04197a17a3068682f6c3c9a0c4d044587fd42f36095b2dcb836037f031f7b0b7d8222c17160bdb06959e53b1f030abd0b2e832f417b617db044582a2c2eb60a3b056d827ec2eda1e7d32348ab1357036737399372e06189a1eed04e97ce07c7020cbd0feda9404c8a5e381855e85ccc2cba1e5d19028222c2d360d7b0be982f4c1a261eed05f9aa6036b03173339c985f4c1c260d1322d987ecb0b030d75041b87fdc3e9e96810ba287fbb5303743106218313313030801052e837d4197a0bdb0bed87f6c11160a8b0f4587c2c2eb60adb04cd85db417da0c4d04a687d0416420d80cb40c5a758d021e6d049f71a073902c281049f85f243d863e4f05e1828ec1276088b0f4582f6c1c56171d065ebe4041179c28196ec838ac3d16093b1f27824fb3903bb0174408b76458fa0c2b0715834ac11161e8b05c585eec127616fb0b719ff0c3fddd8818bd1834343d59e881c4408ade4dd865526c440ec2042cba8080d840c5ccdde021fb30fbd8222c2f76ff00c040dbb0c1979ff01849f85c74d35624390ff77bc062e669701044585eec15c617f33761822f32e030a3b0fbd824fd8e03171d34d59a8a455b1bb01d0809c9dc127d9b0185ee8254c1839ab018b8e9e0eb96031fc9060795cdc1b520ba90fd4821a43cd20999363b82b3c127e6bdaee80c228c12ba4cc8f680c2664d8edad018f6d828ec3ef671bafa80c5a8cbcfa43490b5d82e8cc26da5018f458384c2ef617d2fc80c79742cba61e2ec80c2af42d8a096f06f78cfa512031e7d0f91833647c61d101a93b833e322030cbd24f1822f34203fe0116ec704063f660bd504d47f80618560e2b06958222c3d160b8b0bdd824ec2df6799edb00c5af4168609430fb27980619b21f230fbc8238c170a0b04dd00c22dc1a1e3c2105ed87f6c1876088b0f4582e2c3e1617eb0b8d9284cb831c2018b4e9bbfc17921f530b249910338030abd0fd187e142f0a1e7d066c82c1467521f78ca00c3424161259370b4e837243f0e0a073331760062f921733056a832e49e3e4bff044587c2c12d6176b0f7587dece3de09c524b782eac3d160d1b0f5a829542caa09a90fd9837a418c60944a5ffc26ac1c3617bb284f87de287ff1ee5057285a7c18be41ff0f238281c2d0e1f8728ff827442da259370b4e83722a3ff0a710f589bbfa83ff1fc93b7f836a4ddff169d35ce53bfe163a6b9cbb7fc7f242cd21eb105c485a741b921f8705039d4bae5ff67e3228697c3464c2168704c38281c160e1e47062385a74180275992946837241792169f062f833949efe0daf19fb8a7846a314f7f84bc946faeeff166d2e8d909daceff0c050b6297afc1b5e467f0f7285a7c86fe76bf0bdf50dfecfc60dd122868c9841ada16870f438261c1b0e484305038241c160e1f0704138349c182e1e9704938229c188e17a71ee49defceb31467fb59f831b42cda48430bdf8e60ccfc60dd1228685a1c3d0e098706c38281c120e0b070f838209c1a4e0c170f4b8249c114e0c470bd38f724a37e77bf2b5f85a7aef7f0c010b5e87ccc1aaa09751e9e824e41a720d410f7e82634937e4f3f068485f142d4a16c90b49830cc106617a10f398382c198549bfadd78368c7e9d51bfa9469d66418be4a3f0b4f57afeda1a6be31cc19dafe2cda4d3eab5fc7f2412f2533f062f9acfc18da166d242185efc73060dd10b4387a1c1b0e0a07048387c1c104e0d270f4b8249c2f4e0bc51ee493cfc2cd21fd505c4825d411aa5868a79fc7ccc3eaa0975041a820143ce60da3168c5acfed7b60b1d3faf9cc9aa67f753f0b3697d7c9bce7563290b934fefebe6bdaba9fd1ebcd47e713f060287efc14da7327058e9af6ae27f17c90fb787efca3be0a6d339b85b549bce58171cec9612c13520b1d0f349e4dad47f17bf251fc79fca7be08613ec1826ac1b560bab044582a2c3d161fab0fbd859ac1a3667df0fb7970e414220d1106038341cffbf0a07058385a1c2d8e0e2706139484acfbf17330fac99cbc4c1e1ff90f6a996cc3f6553df993085a1c3d0e0d8705038241c3e0e1e4706638209c3d2e1f97049385e9c7b9241df37af5477e3f2a486f13075077e3f921f3306e894b7c136a08d50faa879cc2cd2083d3b00913c43cc61e53299354b7e2e661f3304ba8f4f419aa175904028207c3d0a0cb906d187de46b321e7304d587ad413e6088b062a88c0afebf0b1d3c1d57d7e8cee4a12b7afddd7c3edd4f5f8b6a8983aeebf672f040f55d7e180216bd0f2c825641ab20b59063b82d3c119e1fcf0517834bc165e1f810bbe833f4a2be0b1d0567879b48f5e0ab516ec900ec1c55515fb68f82e6484be08e5055a87b9415ca0a4f0f279dcbca95e65af35578281c3f0e1f1706e49e164813d425f8fe482ec43c921715244f9f27c1b9e779f3b979c17c1b52619f3d8f85e3ae0bf7b1f0bc79615c9f3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf91043d8ce252f21af918b9985b8c15c61f2306f99c424f8759791855e87eec10f60a8b0f458792c2cd60adb052587d442fea1fed0401b7a458241b391855e85ccde382b991057185eed3322088b0bcd828ec3ef60d4d0f3e87ecc18861f9305f987934aa5e0af704308243d0b23169d0624904b373230abd6da085ccb33230abd0bdd8222c14761e7d0621946cb632317330459ada442f76088b0f75828ec3cf684c1574877a46157a0885066cb9d035d230abd0f3e8290c2f4a0c52db48c2af42dc60ae3045182c8c2f061e7d051d8222dad41da91855e85ccd592216e305719cf241be61783414882c8c19461e7d1ec49de9b052317330fd99d0c43ef61f2304459f0eb592317330bdd831ec1116098b0fbd820ec197a08bd05f98a5d30923df11784885eec18f6290304458262ce1525ea9128c7c246157a16e305719cf242f06732715bc87c8c19466e17045e77c46157a17330f8c8b76458fa0e2b0695837cc2f061e8b05c58e48c127616fb148285b8b76230abd5690a7f843d7a17f54c88b2d852a22dd110b7182c8c3e46831176889cc9b0623502b134b8b764f29ddd118bddab584d451ed1196ec830ac1456088b054585a6c153668b2ca88d34a4129a169b0445830ac14761f7b16ecb1c03322308010be482af411220a910f488215c2cae0dd7041b832dc2e020b29530882184129a099b05cd87a2c1716087b0bd585b8c14060af968f0798462cba3ac4d308ea84417b61fdb28158222c3d160c9b04cdb95035423e8110b7182b8c6a060b230f91834dc2eae16c5760885cddb822f541045e770462e32171565907b0467b1e222718a28222c19f6169b0f45831343eb608ad0bb6822f489f6171904f885c550141e8118b9985eec10f6088b0f458326c13360c4d05468f63c1166165d546085c4c16462a76cff0c20042f920abd66b0bc7053ec2cbe1052e9746ca3660df565b085cf419221e91370b82f343f0661370b2d72f86100217c9657082244152216910f488595c1bae0837065b85c041a6efae10b9ba478410c21e4d055ebe78415c61f8318d082a341c760a8b054d7e786157a17bb043d8222c3d160c9b05d582a342c860cf968f0c7c441aad91e18b99b1b842d8a08d70bab890e42f76088b04b587dec6b061fb2e770c235c5fb20ae30bdd8222c12d61edb1ac1837738dc317154370c2e659641fae1855e8f63c444e088b0f3e85eecafd9cae1840085f24157abd6115bc8e7648bfa3f8516ec9e53de6820cbd2db69a8a418ba1e5d0b7182b8c487209a921b18348c3f0609e904308313413ea1ff506c082884109e0bef4b40a2387a1c20b99048fa4383a1c31ec50f976438618021fc9050f8307c1ada658d04c885e448e8d9f61860087f241c820941057885bc418d20a69042b8223c3d1ecb615eb0a2d8456f239d904308b76467724362e5b0e840556018b61deb0917f47f0af34104bb82c543d8a0b9941b0c5b242d3a5edadeb0fd404901216e31da79a6ab5ac32b4f16ec735862e6608b304b98597510c2a161148195ba42dc60ca378b07e5865bb20e2b069587a2c1716093b0b7d9ff0c3eedf161b9938b7641c561e8b0fad85db342c308010be48224419221e91042b8375c196e0e010b80b74041a6e96612e6a85eeb2cc316e305718348c1946175739838222c109609ab0b4d9de9c2e320c99054c85b141ba28261069d8262c11b6176cc130c7f24157a0a3d0f3e8c6842f461f8304218218417c21737062687de49f3e0d6d04fa85d643d0e75830483836a43cce09e7066e834b310c3e061042b8595c1bae083777d078186520656e90b718328d9f42088b06158b764e64defa18448832ddd741cfa185ed9de9c2e7a1f1916ec828ac1c560d2b054587a2c171609db049d85bec9375eba1c59085c643e320899064cb36843d6e2c7d16ec8a40c1c560d2b0b7187a2c1716093b0b7d9ff0c1a3dcda1840085f24157afaa153508b76419220a910f48b74042e2a0d376b508222c12b61edb051d87dec3cfad88140d0831ec1316083b60d0c37742e7981a18b9985b8c15c62ad906b985d5c2fda16c5056d82a2c3d36fb20eb50c5eec89f60ca30b7169a86185639d90445a0483f54309f171508b76452060c2b0515838ac1a56088b054587a2c1716ef40f150c20042f920c91054887a441c02dd010b8a834dc157ad0c16c5085eec18f6088b04c58256c3db60a3b041d879f58e82173cec50c5b8c15c60ca30bab85b15f642088b0b6582f6c1c12173d0fe2bfc850143169d5b907fc8610c21f11068882844b8722a5f06038341cffbe1736db90c2f24188e0b0704c393e7c2e6e0a63046b7ec8614761f7b18d08c51410c217376590c5a749fed8b21855e832f556020bdb041d8ade41116098b051d831ec3cfa0ae30fd18235ce64dad21840085f242e660b710bb887dc411e20cf104548315c18ee09f70ffb82c3c3e1e0a8f048087c0418520d294f60bb0841166165d5f10b04862d3a5ffac090c336c749e44fadf10c2af419462b7922fe859542dc60cbd0b9e85eec3f762a77054c8222c15161f130fd587b6c1476173b0f2582aac2cd60adb0f3e82fb4749eb0c10fa887c14110a1ff906ec85ae43c860b8d067c7b086157a173378e0b27042f761fbb043d831ec11160a8b0f458262c3dd60a3b0fbd85fec15560aeb056d859ec17560b1b041d879f43f66168304f982e8dd3820add1e878202c121e0865057b830543ea6cbc10b8c822d4127a17ed0b4e8312419265ffb322083724f41e1f110f3b72f06157a1eb50b4e831242f2a5ffb322087e5411eecdc106e4b570410c20dd90f268590c19f1cdc18f999d3b4461e169315c7757061b921ec92338821841a120af9319e983f43cee33f737b27a706117a0b3506057270615c62fd90bbb7c706157a17330b4d8266c11161e8b051d87dec10f61e7d38a187ecb3d830abd0f5e85fd5098286c10f4d8266c15161e8b056d821eca5c61fecc360c5ccc189a094d516085b8c15c635030f91913ec11160c9b051d87dece2f61fb2d160c5ccc2f76) (ReplayFast.packedGroup 6 0x65e305ed85f6c3fb6083b044582a2c3d16098b051d85aec13360c7b0b7182b8c3f0651b34f9885a8bd21317c90b99ba7c410c2b8090f8a82a542d2a0bd706fb82d3c1abe09df05ef820fc1c5217290b59bf024942609e10f858322d3412088b05458f86417b617bb04ed9ebd411799a09fc0482abc94260ae105bc87c2c1116164b053582aec2f761f511ab085b8bf8130aaf055ebe024c51a1f0b06458362c11160a8b05c582f6c2f7609db059d822f563e20ae2fc04c2e651681b809840082af42e664de752f89bcbc73b23f8515bc832f4117a5337062e82b74d45216e305719cf25e1222439069185dcc2fe645c90fc18210de3821fb3062687dec11f60cfb04fa8330411160a8b0f458360417d609eb0fb582884124209ed0476bb5054a8209e927c3833951be2084f42c082fbd11c18df1860087f243de2169d0b7b82e64dceda5f1b9939cf24ba3617bb1481822f41116efb0f4f8f47c48db617c9055eb07c42e65b1f1d860879f3a3e317c9055e85ccd45e2c1f18b94836cd8de217bb043d831ec11161e8b04c587b6c1476099b041d879f43c9af0c1045e71bc6157a0ae35978822f417b61fdb044587a2c1476099b2954879f365e34ae3055e87b6c147628d8d178c5ccc56f20cbd351485b8c2ee644ed21b17b3c62f920abd0b9987af572e26f6d3ab18f084197a08bd407887c8dd26216e30b4a85eec3f76087b27e48222c15161e8b25998792c2cd6099b72388253301e317c9055e85ccc8db61f15054a85a5417ae0df705a78357c13be0bdf041f838a42e5216b306d9825bc155e0ac576b885b8c15c60c0304a685a6c1336088b0f4587c2c3db608cb06ee832b4b7c60b9959a07b5c6100217bb043d8222c3d161f0b0f6d8266c3c9a094d06ee82c34101a0d80dcb8c5ccc10c2c1710f8a8377dc2e2732739e49746c74062d031b81785c63e466a290b71705c62f9217335c3887c8c2dc617bb0fdd821ec18f6088b054587a2c13161f0b06158326c3c96166b04cd820ec9426628d1e10832f4117af871663882a542d2a0bd706fb82d3c13be0bdf041f838a42e5216b3055787b14c1c5cc718be482af4a66e4b3334c683135c8e30d030406822143ed21f50fc38c357d2d01b871f4388357c117e9680f438eeec42f760c7b04458262c3e16083b25098f084197a08bd77d882f5c1bee0b4f04efabec3df634b3339936bec62f921733054a85a5417be083f071485ca42d66096f055782b14c1c5bbb1855e85b8c15c6350305918300d5362ddb1399387a742e1e1fcf44d882f94c65efdb1857287b957401ddb186fb82d3c13be0bdf041f8337c12de89b1250987b943e16089f05cc8222c2d8a437f0b4d82f6c96ee16ded4d8c2f5c156e7326c4d8c5f242e66c6b1399382a542d2a0bdf041f838a42e520aaf0f629838c3e160c8b044582a2c2d360bdb054d83134117a08ad34c671ac62f92173304ce82e74784217db054582b6cc8d1cab18be485ccc11a68f310f4e826741b3a08b7055b8343c2e1e1fcf06ef822fc2dfe0dff049487ca42e7a0bdb0fed820ec11161e8b04c5830ac1476099b063daa2c42e8a0e1ed458c2af4ade216e3057187ebc162ac0b10f269bdb46d41c0b1843082e643d8a9f313f53888033e630abd0f91879f43f460e1ec798c5f24157a173364e887c54112a0c95054a85a5413ae0bd70f7b837dc169e0d5f04ef82f7c107e0e290b9485acc1b6696310fa2a44c4155ed9310f5a8386c1636171b04458262c17160a3b063d830ec2dc60ae3045e87c8c3cfa17a315d7764c62e320a9945a07a4c6157a1f230b718f8c410f60d030f4591d9322630abd04bcbcf449dc68e31448082af51ba20ae30fc18210d27a21e4cc718c2b8441b20d791b64837bb2c630abd04b78ef842e2a169d57e882abc8dc656f142e8bcf455ba217196c80ad0c517a27ec90f3e85b8c15c623e10fc18210d27a20c4d0f2687b34ebe2173d6aa08322b686316bd0f998337dbba20dd104fe85fd54ba2089f06aabbf4410c27501245d92b64e8b21efd05858254c1a861f8706238281c160e3ded05d38242c12e9efd1d3e882af35fa30ac51cd788c3d66827ea7054c821857a821eb4d3e8d3124129a3ee10b7182e6c11160a0305c587c2c2f563fc6c5e8dfb246a05f3d1859db8d0417166ee2c9e8c5a6c1736088b05c587c2c2f5675f1067c777462d46b5d146e885b8b5ba30abb75a087aeb1ba317bb3571944236ba30abd0f3e979f4c8e60a3ad2e8c5b6411260d24c2e8c33ac15d6088b054587c2c1b561e9b79a0727471ea20b450ba287d14118a16b505f787cbc2e2a084f060087f243e220b997d68a16042eeeb6d10448ac3436da389814b6875b46169a0dcccb68c30043f921f1105ccb2b45f5a30941057885bc414d2088f0f47a0d8395a317775968a4b45c9a1b2d1c968b0b43a5a31f11586864b46b096bf816b2068b462d3a240ee168c5c54173285810427b7346123eccd10bbfb2c8415fdccd1ea68b2c841afe7ea704777534611fe7ea706777934618021fc906208290413220d910bc8826dc3f6e0b370fab87cdc162aa0d0d868c32dc3d6e0bb73f5385d5b41a30d6d3d33703462e6617bb063d8222c13161f7b041d87ecc17e608bcc7a8c20042f920abd0b99aec441726a251054887a4410ae165706eb820dc196e1eb705db85c041652ce516ca8bc7057322fae1057185cdc2f760c7b04458262c14761f7b041d879f43f660c4305f987e4c3c9a08bd0b6b821842e320c1542c876546157a17330459b454415c617830f3ebc9441c75d151855e85eec18f6088b04c58256c3db60a3b041d879f5b102165d60d073946157a1ebd6d2882c8c2dc61fbb063d82a2c131609fb041daa305cc21da518b99ac94415c60df30fd9823ede4a30a8b10a76c94618f6098b041d85fd5d021a251840085f242e66849105b885dc43ee208f106788315c18ee09f70ffb82c3c3e1e0a8f048087c041852da910b8c8326415320b35045a85c556322b3916fc89746c6a0617bb044587dec3f660bf3052e85cf3bf23)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ce99b1bae3a3e9d38a6963348f263a9d317c90b9987ad41a4a09250f89830258201b8e9bd9e87de3b1d3a8e90f5a89a64a3bda8e98f6aa83a4138617c31e4c9d0c41476294f77a4683a690def96963b485ccbfed31fa30b5cb440412899f6986ea85ccc3eb2f96926f787ecc1946165d0f898a9dd380208e2e3b4c7b5596d2088b0fd587dec3f6667df61e4bbd2396d3084b04d5833ad82d27d82e9b4c2cd4116a0b3d16ec830ac14560e2b044582a2c3d16084b04d5833ac3e360cdb04f585a2c3eb6093b3ec1bf9a5ecd185698ba282c7bf2d30a3b049d834ec1676088b0f458262c171609ab0535833ac10d608eb06c5992bb82d3fe690fbc605a7cc021e7cff34c2004157a0d790690826e42fc21e7d0fa0a9d23ecd3496f0fbc884bc184a0825493488acb8cd30a3b049d82cec11161e8b05c585d2c1c560d8b2a64629a6aac669e712026c9a6f16a1e7ce934d6cbc8dcd9269d1e482af3c4d316c5040fbf1a43edd82698b6293e7bf8d3672f6c006f1a61c5217290b59be023d8d3a2d165d482a6412dade290607bdea41586558d0b4eb43244dda263f3a80950bc18be0ac5040f87dbc15aa260f070d8246c1636088b05458262c14761f7b0bfd85cac13f60c7b57a4bbd24640a4818fbd4c5a74bff656e75dd49d40467ee263f68649833c18bdbba991879dd3491b19ba9ba808cfdc4dda542ee5d4f54a419329ca9058eac6a56a520c0f0f629379c1586f5a90fb79b435079217bf29d38ebac3fa227c2fad4fdd25079217bf42d487efc710aed297d64616a6cfc65f0d22868207c822a77e3062f94fe42d3e0ad51d076c6a614da166d0f3687efc2f7e0c0f0f6299f8cbe1a450d29d3a60a4103e0df905fc90454efc61f6f045c85d6418be53f90b4f82b543f2a260f070d8346c11161e8b0f858252c1856096b0fbd87f2c100217330ff8bcf248152d7290464672a6100217334394829b42cda1e6d0fdf85efc3d8a67e32f8691434a74e9829040f837e417f241153bf187dbc113a08b90bac8317ca7f2169f056a87fc43f2a260f79e48386df792088b0564823241296096b0fbdb5ca612420c890fd987cc418c62106c394ed4a4181e1ec526f382b0c113af74941e485efd5a527f352f1989bb4a5b2169f0fca93d7c4c1e734f17e087b544efded298b2a9653b5a531f6f35f19b43480a653a6da94c3275f451d5298f62a84a54a51e5298f36b78a34a5399290536859b43cda1f6f29d385efb3253169d2f6db78a43ede0c0f05cc8fc241b926bdb0561aab2342539c290b3685a74bdb69e296f14c5c75f4519e29860782e647e120bc906e4b58a54202c8c8eb14c300415860df905fc85e84184236ecfd14efe2415861ec305e18f93c14760e3b049d8222c15161e8b05358386c19b60bdb06a5835ac1c560cfb43a4670a7b0520a6d521482b0c73b23f8563a48303c5bb2169d7164690a70852e02963a4610a62f7e0b990b4e91f3bb05388295414660a62f7e7d8b0fdf6a0a78f921e6d63a4620a61586d028f814c5efc1ada1fbee814f1f243cdae0298f6182f0c7c9e0a3b071d824ec11160a8b0f45829ac1c360cdb05ed8352c1ad60e2b067d85c750e91c7c98bdfa1b843f7dfbc98b9982f2c3f96088b0f4587dec1a3650d30fd97cf263fe21f1377a485c94f7c60dfad1e4c340c1419c3c993aa879ab07936a29052e8cc3c690a0bdb0bed9be9c11160a8b061587cac2f36175b051d87dec2ff61e4b0b2d82b6c13f6c9c90bf8830344b51c9c9840085f24157a173306c0bdb243f665bb32f19826a417aa08894fa4828643cfa093106fe85ff5ada1f6c9855e8228ce2ca1e7d730885ff43caa165511c77eb262e660bdb48648222c2dba2302d564c300417f20df90fec820e42f42384706a078b26100217c91cecb2324ce6e54290bdd87eec14f6088b054582e2c3f560a3b0b3582b2dd1920c51046085ec41c620a310ffc9e0641351e8c996c2893147965c8c98fe49e4dc1b521e6976807432691b27798c864c2af417b6290f044582d8c1bfa179b06a68bd333e930bd5210c7bd262cba8f48d7a4c30242ca26276c7a4c7c4cf095f749870d85c6c11160b8b061d8ea134e9308930b9271d262e3abf88c3a4c20042f9281490b8c87c6411320c99054c822d5a892c14952a4826a416e2177106788315c18ee09f7058787c3c151e0b150f6287c444c9e0e0f3f5385a748f9e0d76d2a4c20042f920891064885a4410ae165706eb832dc69ee1f110f62b4b443e0a169d055191f3c1a6dc149e32485f23029317c90b99832f4117a1e5d052e859748c5243e93a188202c2dba09dd6a24be9258c9308370ffb826a3f49317c96924826a4112208570b2b8375c196e0bb731f1a9123a4930b71062b831dc13ee0b0f0f8782a3c162a169d1f7b85a7495b248d9047b898fc4c1e0af6ea24c5f241aae1e7704d469126100217c93a17ba124152216910f228235bd09308010be4826a43e020e0f048787cc4162a1ec52f8685ddc1bf208b904a26fe26100217c9655882394196a0ab5049a85cd5a3120a910b4887a442d521ea90b8082ca4157a95890f5e85ccc2feaed89045eba04415c64629568085fcc11f6088b054585a6c13b60c4d045683773db130bdb0fed940acdeda088b0f458326d76819589e4c482f6c1076088b04c5828ec3ef60c7b0b7182b8cff8608d6e4c4c32f4117a165d7d70b3b83a31308010be4b8c2416e217710678832a415520c57063b827dc3fee0b0f0f8782a3c3e020d290b5e85ccc3c928889057287b9415ee08f70b4e831243ea6ab012ffd8ade4197a08bd76a08597415ba088b131b828ec3ef60a07156c87ecc981e1f870f8bb034413e6090f4f60b3704dc2e1ec9233885a0c1a12633d0f7e87a4c1c660c75307e622263cee1f115580b7c2415c6169d2ffd8ade4117aed410445ab403be1317bb043d831ec11161e8b04c587dec2fd60b1b041d8234c2d3a5ffb26078243d5612260f047b9bd3495b1ab09857b87f9418921f53322087f14d4060dc8f184c2af42e66ecf1748482acc7842) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd859742c7eae745721715655cba1643cdaaab98f3fb52639573825904979b064131e6b3905c787b148f4da2b9840082af5b9720859062c87de3b973e8590f3685c555973f0b94c5c99f8c64c2168704c38281c160e1e4706239d664a51a169f69b48317b31730abd0b6287dbc103eff6940b47c2e610c20cf9057ca7ce4103de0b986af822fc1b7e8580c05cc5b14dae1ff398bee87ac42c925b3ccf9cc2004157a0ab90b5cac9a31e7317990b2b8255c2cee0b4f0467820bd31320979729482b3b76730b450ba287d14118a0cc5069a87cd4109e0c015a9c8250416e20857053b837dc101e1e8f04bb8283c3cdaa899068a87c44163af358da9cc5f242e668259609c82a542d2a09d705eb87bdc129e095f06af8277c107e0e290b9485acc155e096f058a956cd1681c139ff1cadba59ab1fe39cf1c87f5db0b2dd58cf1cc335c11aee6590b8a85c7c3fde1777631c836bc3cdae35963ac718e719b2081f058e879b58eb1da39c2c0b1365647209370f3f831fc11a6d498d91cc79b54eb1d23984bc823142d3abc38d11ce9564126e0e370607ae26378739c396e1ce0b641c6d9c39c2c0b30e505b20c0ee61cc792589b2e439063f879b410464976f21cc2ec54bb298390f369904d4ab2084d3797660e704b209370f3f82e6520721fbf0536a00e591919039c12c82cb51fb2777f401cc2b0c95b2169f0f7287e543eb2d8e9131f8317b1fb382590bdfbc0a507b20ac31e4c92b641476093b069d85a7c11161e8b04c587b943f2a1f596c74833ac1c360e2b067d823ac1b8ad4e8c1ece0964e5fe0db5040f90ffdc4d20c5f6aec87e5490de9f690f5a7576704b2169f4a00b08034bb30bb1416c824dc3cfe1f6f0b6282e6503b21fbf05369af6c79320a3b044582f6d83b23d770bdf70766119afad8c0ece0964cefe3c99051d8222c17b6d6d9412c85efc2cda0a5d318d75b66119a82d9063fbeb643ede16c549a07eb6795b21f6f0fdf829b4173267cb2c6d72b663cda641352ac82134d2ee75f0c96cc29dc101e09770507a0b663cda9198fe6cc295c129e9be8ee6cc7f2412f28cd9063487b15e6b18cd9fc6c87c541bae09f706a782d7c1bbec4d9e1aca13663cda08defc6cc234c1762fb590f36bc364179e173f3b5cb1d23e1b317c90b99a09655eb20895064a82a542d2a09d70f7b8253c12be09df5e346bd679ab2f7590febab563eeb3d75905a2b78a3aeb38759065b82c3d4eb3171d63acea265f4518759c12cafba3f6b38259063f8333c1c6e087f0faf838fc4f46ec68f9acc7f2504b20a695a2c825dbc6b3171d06d768d662e8a0beee1acc237d7ab2171d544c6f5662e3ae498eeacc35d4119e0b5f56ace61651ab1cd59852ba6fa31ab38259061b85fdc101e1f3f04dfa74634ab30801055ea096582b20d7505ba85dd42cfa1fd7061b85fdc101e095f0f9f826fc16020c81628c7056610020abd412cb746410b20c59052c8295c3cae0877053b8253c3e9e17cf5ef479966103e1e6d2c639011c3e22825904d787abc131e166f0f3b8355c3f5e0b570537825dc10de0aaf0b8ea146304b30c2f05ef82afc2dfe1fff1b1c8da6414fec7490411b78a368b35edb1b237516748b2171d3209be8a348b30daf058ab526308b398596c2cba1653a31d8598f36838fb30b3171d071f7a16610020abd0b8c87c6411320c99054cb1e6416ea1775061b85fdc101e0b5f0f9f82afc137e0b0106408d0041116169b4bcc75e663d8adee8cbccc38fd9fd2171d062671e67c332097941ccb966413ee2dd90615838ac1a56088b0f4582e2c2f76093b0b7d8f26481b60beec1ccc2c3c5bb20c2b0715834ac11161e8b05c585eec127616fb1e4c9036c123de599e8cc8b76418560e2b044587a2c2f76093b1e4ca840458fa16e37cb085a749595d1998607a46662e3add18f0ccf3a6416e20c5704fb82c3c3e1e0a8f0f3b834543e22d528e74ccb76418560e2b06958222c3d160b8b0bdd824ec2df6dc990beb82fdc2fbe0a3f0b57834543d8a1f11494c8f93c11bd9299d0808c51473b20adf0f6f835bcd7c68268ee4cfb265bc520c7ef64cf78a411a617150f3f8283c126ed499853fbb1a41b5de499c24c85abdba3208dec24cc25e5f45208dedc4cc283c127ed098cc4cc363ce992575ed44cc2d142e8a1f4504628213dc131d099853f879fdc631e099e98cafe243d860ac30bb185c5474060cd742c0adc64b18e1f110b37b9c636e33171f05f7a1c65ce330c6f04bb821bd0a318719860087f241732b319057885bc414d2088f0b4e98d342d91b319a4a7b7343a6330cd705f7a8c63c6330c7f4e8c68c6618fe171f42c08283c1a3e9d18ee8cc208d7f119d19840082af52832851905ba85dd416020c810f57823141c7ec519f80c85ccb0a338e195fc487b0c15863e4f0411828ec1276fa290b8a8222c3d160b450bb182f6c1c560b991d0182ebc2d3a26ed3ca7970e49fee17aec70ced864118a0daedb0cfd0641b5ed2690b8aa706415863c9904e185f0c1476093b2f0c8222c3d160bdb0f7d838ac197a169d488085efcf4720b9925e5bbd243cba484ace0cdfcf59832169d658073067e9d2204526e37d06610c20daf3a179558b2833097947f48234c162a0801055e85ccdd8d20b750bba82c0419020e3f780cf3fa49166169b04cd8222c3d161f7b0fed821ec117a0cbd0b7182b8c2fe63db4e7f4c2b0cca5d8fe985a285d143e8a0cb50f8885fbc103ecab10f6185d8c7406494f616866fa610020abd04c085e6410b20c59052c8795c10ee0a7706a787d3c2f9e0c2f5ef4c24bc6d2e8ee904c7a37a4162aa2d0c6f4c2c54e1a6fee9053a859d4158a0b8f0fc785a74ea0233f731cc898fc189e164f056a8983c1c36171b044582e2c12d61f7b061d918a41489fee98b4eafba77752dee9a35385a74ea029ba919fb98b8b1dd308c56b74adba63cda0cceeb74c5af43e668ce9047282b943dca164f06278333cc826086105cc831243ea6169d3a8083724d2b257990fc38b65c140e1e930b498329c4c6e1efd0f398242d6c01) (ReplayFast.packedGroup 5 0xfb5906d761416163adcd8fc82c7c45bdd1b9058466bdfe411ca0ab5049a85cd5fc0a08b705e785cfc13fe087f0f369dbe42e3ad188ff02fd81413ae094f04af87f7d5c0b0b997dbca381705b21f5efb02c2004157a8259790282dd42eea167d0feb85fdc3d7e09bf0580832041c7e1e6d0b8eb1463e40b0801710282a041b6ebdf8f102f08154ef2ac04e102c2af42e6682590f718378c2fc60b9975fc6b01611a6cc05fa02b94a55571f40584bc82b943dcad23905cc970e41c0e09070563ac01544721e6d062f85a7c3cfe82597f9c9bbfb600b0b1d2e1c8301c1c0e0a0704838285c3e2e0ac72f51a0b6504b20c5f0b4fbfce49dfdf7f9e0bc8234c157a1733412c82e642e2ad3f90f718378c2fc60db775fcdf4bc2cfe0ac30411829bc47ee704ce9fcc20042f929df9054085a042d521ea95efcc38dd05b299b8cefce95e42f92e77904bca9de5f3f21ef704af838a42e521f5f319c879b48dc5f9f9f4fcae7e61c7ed9f98f3685c754ab1e9f9c12cb48e41a220a112e1c8301c1c0e0d070b838281c120e0b070f8385a1c3f0e1f470b638389c142e1f1705738351c184e0d97047385a74bd463dc9416c8303da1f292f90f5a83355a5f2df790f349205c842dd2f984ea8207b25f31f33412cba3e5bef209e92c2189fa509f2569936008dc642eba1f6d0f3985af504b26eff2431a6c042e065416c27ce09642d3e1f950fb785b14a425e8f98fe4879a414aa16690fb787ac50171d0f9870d8346c11161e8b0f85828ec17563c99785c77de62f9209a9319c830ac1c56088b0f45826ac2d16093b785c79de78ef2a779db74bf3638ef3fb790b4eb0de3f6f317c90b99a0964112a0c95054a85a543dee095f041f838a42e5216b345a082abb86f3cd79043087c44e2321eaf0f3b859bc3cdad458e6bcf55e5b9b20a8f04dfb68e3aaf30daf0f57879dd6471a5798be485ccc133a0d9d068782f3c2e7e0dff043f879b43e7a76b92b78afe243f5e0b1d0f88b736382f382590b8c87c6411320c99059a822d5f4f20bcf0b9f827fc1bfe1715043f879b523321faf433cc7c45af31fa798be485ccdf8f20a950b4a8275c3dee094f04af87f7c107e16b3412cb64c43ebe82d905577f1e62d3ad4790469ab1e5337297b8d63cc200568f20a817a3cc5a05b871b479b19ca26e3a8f30abd0b99831f414fa1ee304f185f8c1b6e0c8f1410830ac1c56088b0f45826ac19d6169b0b4585c542cfe1e6d6fdc98ce42e3af340efdce096414de23f70f629f14cbdb633f705e49a56460bd97b9840085f24157a93b9042c8316410ee09a90b8a830ac1116164b04d5829ad957263390fbc64ee7d0b21e6d0be48303c1c7e171504d4aaae418560a2b071598ce411160a8b0f45826ac14d617bb06a5835ac2d16093b565c6e6e6131e6b396bcc666e610020a810b40b94a41c6d89b98400b86e43d02e8590f368303bc37317c9055e826a418560a2b07158222c15161e8b0b25826ac14d617bb06a5835ac2d16093b7d5c859f50d73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x168b4c2282185008a23f70b3f879b42e3a7ee2cc22c5c542cfe1e6d0b8ea0964dfc6d799053774117ff0a0cff678282dfc2cda3beec022c9c7c47edff8585369f5b42cfe0823053782c543d8a825911fb82e65bdd1d7858f24af61416e20857053b837dc101e170f0f47a5a15970a1e6d050772e17d0b2171551c28283dc70a0979496c78e17930a0976d1c2c21843e220a0f2249825db7b0b1f33046985c55130a0c7305db82a3c125e083f04df837fd2d0a0bb14cc2829b42cda0aff678285dfb330be8596d1cb3a143cfdc985c282be8a3130b0bb105ccb9a143d3a0cb7058785f3c13be1f3f4b42bda15dd0a1e6d063f7ba17d0b20c7f6742f48e410c24492fb42c31fc3cdae8596d1c65a162d6abb38f342e0965790ac5050f36aaa14168a16b55d9cbe4143f5daa85c12cae6e5c50a9285055787ebdbc519285c12ca19e3c50b82590feb85fdc12be173f422c6f216157a09790462a3c143e320899059a822d4156a63397c42859f43fae095f0b9fa1ae3f10b0801055ebbc15210a0859062c8295c10ee094f0fbc9b1245bb19085ee1ca7c1414da166d0f3687d7c2f7efc790fdf67c171c0ac798f782c2f3d05b2087ee782c2cb572098f05fd82822dc179e173f043fa95e43cda09350b9abf6c3f60ba7797182ae7e5b872ae05691c970e505b20c0f5a82829b5980a1fbef182c2005e8f2d9f90faf838fc181ed2392e1cad41414da166d0fdfb4fe42f7db505c12cad864b02e0b1d056189bb38a0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84d9742c72517a28a1fcf0697a5a151e71d1458600b691410820a4104488315c3cae0bd7061b82adc2f6e9685532282184126e1e6d742c9904c3e220b56d322ee915d0b21715691cb68e3748b1e6d049b76917c1720abd0b99b5e1418fa0a7d0f718278c17c60bb30bd9836dc191e168f05ffa15a41762d0450b8c82ad45bb20c2b07158222c3d16) (ReplayFast.packedGroup 1 0x64a2a8d65928a1f1506eb827dc1a9e0b5f06ef830fd89b2c9450f8a8375c1a9e174f0baf8377c187e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 106, 113, 128, 145, 153, 174, 193, 200, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h86, h97, h106, h113, h128, h145, h153, h174, h193, h200, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R0.H2 := by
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
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b64 b72 b76 b87 b96 b100 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72018749874179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 18143619719177) (leaf 4227337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342025) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4325655) (leaf 48930482233353)) (.fork (leaf 84114854322185) (leaf 85216110813211))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4325665) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 57727112224777))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4374829) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363)) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 34638576115739) (leaf 34638576050203))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 34638576148527) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4309317)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4391247) (leaf 44535523155985)) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4276569)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 53332555800609) (leaf 4366867))) (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 124801751244899) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264549) (leaf 55531981545509)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 57731273482279) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 891386950115555052973120356392))))) (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 58830516477995) (leaf 59930564993069)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4334095) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 63228563054643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727329415221))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4571525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))))) (.fork (.fork (.fork (leaf 4538767) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 4473237) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4473241)) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 88521357615247))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 1089462195056333739223231561784)) (.fork (leaf 4473273) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4407751) (leaf 114912455614661)) (.fork (leaf 128106595147913) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206597))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 122609976533143) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351))) (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 122610379350171) (leaf 123709890978005)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099727) (leaf 140202699579599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358772959) (leaf 123710025179297)) (.fork (leaf 141302345474209) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005287166179) (leaf 140204310421719)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204578824415)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002353) (.fork (leaf 141304358904033) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (leaf 99517546799151))) (.fork (.fork (leaf 99517815234611) (leaf 117110135758901)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 9866182672))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 11274616867) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 95668786282536)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 11274838056))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 100067638165556)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 116562057658446) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19932512272)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (.fork (leaf 30133059600) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2236563) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2727971) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3530915))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 25301418024))) (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (.fork (leaf 30133256232) (leaf 32280739880)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20201193518))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22348677166) (.fork (leaf 25301467182) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20201259062))) (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 25301532726) (leaf 25569968182)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20201340992))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (leaf 23959437376) (leaf 25301614656)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (leaf 2482243))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2793539)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3121219) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (leaf 3743939))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 18322407502) (leaf 19933020238)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 38 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22348939342)) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22348988500)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 22349004886)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 61 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72018749874179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 18143619719177) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342025) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 4325653))) (.fork (.fork (leaf 4342037) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))))) (.fork (.fork (.fork (leaf 4325655) (leaf 48930482233353)) (.fork (leaf 84114854322185) (leaf 85216110813211))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4325665) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 57727112224777))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4374829) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 26941189365801) (leaf 35737416622125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 757653760568577280690654298130) (leaf 31339772813363)) (.fork (leaf 4358451) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 34638576115739) (leaf 34638576050203))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 34638576148527) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4358463)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4309317)))))) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4391247) (leaf 44535523155985)) (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440))) (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4276569)) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (.fork (leaf 67626072629275) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 53332555800609) (leaf 4366867))) (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 124801751244899) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264549) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 57731273482279) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642281) (leaf 891386950115555052973120356392))))) (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 58830516477995) (leaf 59930564993069)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 59930162339885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 61030076637231)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4334095) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 63228563054643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (leaf 68727329415221))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 70926889590901) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (leaf 4268551))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4571525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 88520954880137) (.fork (leaf 101716168220809) (leaf 128106594902153))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))))) (.fork (.fork (.fork (leaf 4538767) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 4473237) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4473241)) (.fork (leaf 4538777) (leaf 87421711769627))) (.fork (.fork (leaf 102814874558491) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 88521357615247))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4555175) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (.fork (leaf 130303738880045) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 1089462195056333739223231561784)) (.fork (leaf 4473273) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (leaf 141304358510783))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 119311307448517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 4407751) (leaf 114912455614661)) (.fork (leaf 128106595147913) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 1134023806189555049689116655690) (leaf 4407755))) (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206597))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (.fork (leaf 122609976533143) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351))) (.fork (.fork (leaf 140204310257879) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 122610379350171) (leaf 123709890978005)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 123710025195727) (.fork (leaf 140202833862875) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099727) (leaf 140202699579599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772959) (leaf 123710025179297)) (.fork (leaf 141302345474209) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))))) (.fork (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 138005287166179) (leaf 140204310421719)) (.fork (leaf 4497955) (.fork (leaf 140204713140347) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204578824415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 141304359002353) (.fork (leaf 141304358904033) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141303419248833))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (leaf 99517546799151))) (.fork (.fork (leaf 99517815234611) (leaf 117110135758901)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 9866182672))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 11274616867) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (leaf 11274838056))) (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 116562057658446) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2482187)))))) (.fork (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2727947))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 19932512272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (.fork (leaf 30133059600) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2236563) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747)))))) (.fork (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3743891))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2727971) (leaf 3088419))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3481763) (leaf 3530915))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 25301418024))) (.fork (.fork (leaf 25569853480) (leaf 26912030760)) (.fork (leaf 28925296680) (.fork (leaf 30133256232) (leaf 32280739880)))))) (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20201193518))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22348677166) (.fork (leaf 25301467182) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (leaf 20201259062))) (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 25301532726) (leaf 25569968182)))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20201340992))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22348824640) (leaf 22483042368)))) (.fork (.fork (leaf 23959437376) (leaf 25301614656)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (leaf 2482243))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2793539)))))) (.fork (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3121219) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3530947))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (leaf 3743939))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20335624264) (leaf 20738277448))) (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656))))) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 18322407502) (leaf 19933020238)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22348939342)) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22348988500)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (leaf 22349004886)) (.fork (leaf 25570230358) (.fork (leaf 26912407638) (leaf 32281116758))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,1862084285640941804983915515910,149555675439302476629079998582422769678,37634835109332718653455,15659842670925289361162544214577170,20771574467875787060727238515757089,43974660955555465882030788471492642,204715715923834479875035254791665913893,25152079700950013291950002081042470,2795589178279578608743152335584827031729545696354209435690,252573765135816230549585931142220648491,42512821916204311943080085215842348,180786690887057399296261342489443831860,252573765106100831984798803976665862202,32886730854116157514563312765433374896712696565822,2177945403340812686520137377560824216293442,22068687851214777970012097658523746,43567269502090665129625028923592897,28162508964824025837824522574972151971136217367580365482162383450554142914,17525824332698954829484502415053002,196739373710084838569004015051107209419,4753999269073820604872522731724,3169205089899514502266808701133,34400878286054996355003299541553360,139864740049,271180767299607057586199107654264819923,140940972244,145237709013,110339657943,297766625527204496884829708158133866713,281815159004971260743622292214492958939,252573765135816230549585931148931764444,319035490701483669729178003869753413853,24989711405599679413259709092335839,42269670743487100654289191162679521,2951377208353343733151826252002,149531234531,129667010788,139865002213,149533528294,212692057483959033993285391561339703527,212692057414605377573633345066795798760,133428187370,139864215787,142013272300,42918648374063510722972253082226928,3288099320137791868688260272369,3288099321908733349556975440114,3723878398533872701730916634869,3268289863133344097525284802806,28337441763843861025016,26861107749602681131257,212692057929625910616795628322530791675,329669233518336886060441298990878167294,6253303241947906461601457389806342653395161822833120022785,162180745131974368052331511499049046279,149555675439298849851621154694898651400,212692057483959033993285395959386706192,168166896007538530054252413313636372766,3169281252668872079474821173539,230707273439838417453697944837532830034300433597586703654349723584957707489575,20771574467875786934626448950464809,19554580369218378997851973474095411,25962752021863400093065534578921780,25962752094399687139706233443356981,212692057335377215059369014069516308796,19229546761166655046053559698624830,20528185539329207576829329615098176,265862476112590165051119559366939251010,200727545010068634460472869235045372227,421300393734386795733730858962263564012704229598828650824268026192,1644360053834124851057981014944967000494418,1290475696832765104652269197362967413690711,757356370195472797045317198388197294850281501602124131,196739374185455023761037313553412002149,24016036828635119678110564402598247,33208048793643770974568,18255703873922563385206890509406579,24015571433298488652639064568369527,1312249780956414638264158130613817676566933,196735561181581219780415100482062913942,1897368296233227648994565031046893789267657685384811497444436568681125038201770400,1455991589966555668760318742950,329669314667782341296265542130132849063,2177964678688214697677821434983189379027368,30831758551861236223853474155991465,1388501607763564104569820896063327202677164,1039013191120396855938767046779310191877130914620548846756022053275546981894139150377608319485,164836198801978249236536777690477924863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 326606518707324238146375188665260144156596634861507013890429868214072450500849175377656732144159292651724434474202433521072559083666952689804814231337983679985452212086686928838692122595912572440603245258871649742682636085912365216798561448781031679366350391282160223310786196039342992323309367908312961231140318335301931819007727581537371809533408088346198350587346740576995728175940523965930527743738900816868102553581438817733323356399139713330819617642333073261170741410638989420233336953767272894785641954261583045995009794654436417406099429868361236423716365713632294413516887869115499943204827905637399886733682127150892568369194396079479747225803468792179900100942552238604335455295374491806985393345820707510890420372660836047130793974529431421277969150256892935331007112157282879523847416037448350449251543980766257493809790552562198371626687082740757671156976275883842603709103204016661360209438761481797403747080083541122706829809643280007826563890984084008567244485103223171529943838819333900141314838558960551954263567669915293769236179086257661169891981817496223505671925574493056993695455039053457525630676586262595152607277778595150202425404730592391921148593599098659210461264285545701516944428333924315393409411995459046458288077774973607241449466627182254899287680418411696684645573163316382871305903816893531339919299000514144066357481695511457928273617920733548375041262433819773687913816382488346781759653852422776491710993977219121724750106231611560783647120209477847852181307627773926822148178727968522866763830918800929414767403507302214516248103981002247546104086012713583239000597409338409459600532650196982838575621519176835826854441630786535087845891710535593044243000651508309299412533471994645361246921935655951245438743484855200879388316319709320967964715689318890934831519893925977778406087767470487392032982350765001665362574015314378937008567952740050084988291227372208742132624954559313586652061752182597708331926962863714378367494805367420014815849910596600150351787259916720125400943629017044733712331589116763645161997779062684374860292244888813295574123544918966142041029849602198603183682985720141475858729774650887163872584343408448931198477555414927877814262741578163687139157072203776276570335057630265729139948228723454184917009588435455986810075275500623451633680642973643090299200021340838265556087873566263661734559627431518748861496264005217132523534466447461604876698563735618110416691035481945555193549003365677475696041637293673914962091894275724645408321286163432858030852021155442092872959052518994661968119561993823829591867329961069362166917125756568057580645386633318151538433674263339223192912692319899004524433256854744807937815669437248254062896512599108777756932513855827471446074446714077980936487563885910926851407512540164854754305274950555855537475347265885176154223007995891735134541914347107862507446732586463085464883331245177344174832508141450395904590296417767627951458432006841992990732272870395814218219239525945820002080464902493550506618989763113378844711947480449456399931320060610391528868581907636915473061251128880556541279524702182573825067808527940697388102996732197938423221295687800979279713498848771989133247734156932560848022)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [230707273439838417453697944837532830034300433597586703654349867682548228035178,26936109646286007343011323707789931,43162096766047774152942870219264621,149553078914501959391366305154811564659,51428270719529638151090194074699699310297709207142741996639040,230707273439838417453697944837532830034300433597586703654349777628153235903331,230707273439838417453697944837532830034300433597586703654349867715541094273936,1889953984792367656953078124896474386108982815766181832710234458523650395242664941,8511596061658291043850379647216109091857456452571901528034665389327283850377260555208125265515519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 56628501289349114378307172252641193214949195538784095427573884652719895621320020410744134870316605279737738843162718004950741040261529901703373133091445462668483023980342610313316753574167233633971295967614809275012474742461916512600101294737864580377197724059440495244617018971146002662285878100589210877521253771620059940592274224135804309260598302535883214926640553822783469632619835014957588474545644030631240590058844924791798810668005938640816844603552550098358548164410251478098470788610786145310344930198184921521674711147374250189833432352786507180184682459938314158408038823842794427734911791560181563217344274358471708622170565093983013491339346077903032072394710996655108382659547415618660320522506437227376275961233375908161526526392186449018538926708606416404481510634703631772107756718074115206587183581895702630314319237004926420604320271096292003845294315010710007811715846913585190242555647808738592584451870337494273239077724626992554080990063782664478756067975585996745277453977585446139259378124792817928359073941495738716487992997751894648666323834075939685874855754174454439184260893358806762959808168932956202498039270135047488347546022977682021526322016172642558418788112470434835148487629329569978345906752881472004470257236415113294640142174194934979165835219515829673697598809795144138610935131882282848393201973316249522494395678554472928827572181589371011025170876290256126181513563245982356328880753274871891706333482067971763347312437044401128204259687608302272144912164704426191038329938796164260552755432000059140933288217579650721347618074468159926894952390018627708681222832945290301330378453877744938119049856717563928388915623553830753511072538246467164348106601600915739815099313125142647949961729015079724573646157171393438131692268239522889143369526121101190787054578833526287254144552637575924878619135296984209422755813687983396308488952035919925974897409944969631581425114398059502351624071312517421598324984882497586473116904445740067470044355867343065266488149856099339470779686971075986137303526576141422776416970959462052454844575683093412207985905215668917602596021569274870143889830117574016908613578239938609990291840667045302571939476056255643141681369303245203261310790566537176301239011429226421437511653333484633284867129981498958104225844721802181199250103964383734509190970627020066916626645539711982642207918090086028708156466998138967602159500985962712402284532334652965285780301289477108096465683847768284805053321686665310703643699620752638120231443600315410711697685437789654885075109316895347468416058181012194270365016480568805243669101855428375371241802612208729796991072328222657381434564703602239005238594671455441664108922949764300592075321011289197474757880935954871020955084986204313323687731890964731126221334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2177966007916359039027399922791764577489949,2341300877964058310528334680080217579885598,43242750948432238402841872903017506,271180037251692689122488069898568996141,271179793743935201531046476141237638446,30830530399284353119650688324736303,4199373111202938668743448073520,200934070012590888359717717707563248194974566659883646911974167496452150858896190554641713,24649501524097956743659111590468457266152323666843644444362687687212655695175000724786,285803329829594543882776625237187826997,38944762048520955705410162441327928,265862475835286759219624245176182510907,25962752089563983969351706162402622,289791500535351403257753963260164871488,69726994912660289061939866033761480554255231971215016388685619444874809758453238065749865783151203650,36348465030176330186136438178846020,8511596058176057002671761253568548792985732823042327911241711766648179264249911741645658525177158,34888101785837554388561591848637767,140939269448,36348603640774365979220955191317834,34887794776707811614253449079100748,25962752089563983807211123655054670,4536095224758220198756466627919,41657524977320113908159717963498964063937754142035,42594189297145527381072347183256917,487103097633259052834498305780437666576614059545738941324945626462,24015016763624158979734246875469153,249914984625687903935524994637622908259,4912455596463820795857493038436,38944762012252738377101318684677477,329669314529129430118844100839923422567,33816470359288115797027412372145524958649494498947754486390033944403977097270357562728,329669314529127012267078770800868201833,44542568424457712653901311507502443,2753282619418823563321563878764,38944613459447729001544549563110767,40242836263157024156124961383421297,212692057454248473050364196373801211251,23447356888771741744569669006988662,45676208416060176035548359264218801572232045073786,41945152189828673927506035142104443,220668399459952862018772237913366631805,2733473160643470340087429076350,204715715923870748239973569215937516928,2693952182760441666778899551619,4912454387537965143628763895174,33330803136231683529297546895439645231988892789184719606077080841969251025969055438217,30830530399284353119650679734310283,38944762048520955687408959950427533,3941850149484205748954369037710,30831451430300949431451815907857807,24502874109260193320881697697502609,25681544373092875312552165637322039537084415860416920241148069478622315402973546976661,8511596058176360596561027060233929528408224681143227825481730571361721464962134947450729339753878,1644360053834124834132871930343378427254167,220668398984582678007402633110841857434,22392612138036380899976930207602075,200734117808355358642840545602935657885,24015571422417713554258430401975712,40242836263157024156072184019195299,26936099741556029352577140663915943,29775706427637671673137684370494888,265862475865002157194043504385235359146,25962752089563983933327306921514412,69726994908578258237386229985198937918820609051632311367806136035884991076908352999505938543857309104,180786690887057403723516010550748517809,32453915510862602248077773164025267,42837340469862738669863241236420026,5268800961895575607762986800572,5189572799381311270169442850237,43486615319706200879726026239841726,33877178762170169830493645556733759924482069712668133846429153082208317856183020328385,33270094733349629495870806623916853624353008518050106420885066670223996035774576760259,33512928344877845629735739362269793487683309372931623861041543221441359071425227822532,33877178762170169830533138469799203282678760655253900021276258048267403624901204415941,45434994447018386152554990564087238,138791065031,138791327176,138791982537,138792113610,138793162187,41944676733798531495709248820712908,41944914447302065171209562179835341,139867362766,139863430607,139865527760,139865789905,42269195287456958222492404841289170,42269433000960491897992718200411603,145238496724,145237448149,145239021014,145240331735,145236661720,145236923865,145238627802,145238758875,32845135913175251261567681418733765505328291079421684725764127739534524954667753313756,32845135913175251261607174331799208863524982022007450900611232705593610723385937401309,146310075870,146312959455,33087969524703467395432614157086705368658591934303202165920604290751887990318404376032,44218049870799285927118155486926305,140938352098,140939924963,42593713841115384949275560861865444,142011307493,142012093926,142013011431,42918232394773811676058716882441704,143087146473,143085049322,143084656107,143084787180,143085180397,143085573614,143086753263,143087015408,43242988661935772078342186262140401,144158791154,144159577587,144159708660,144160364021,147384473078,147384997367,147386045944,147385914873,147384342010,147385521659,148457952764,148461098493,148457887230,33573636747759899663162479633792585095319193644066237046233557393186614061619706500607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 132129556353499561440063784924081034923883032068948512687479502230556608522719846975245149839879142191956572455603112295287877076779246002777658355529135231434330749748511835504978304179928425111166919250899619348764054974330152811622360987703106430483305370829659147847730678163217432792285876393362374676536252453045766934633156879583684454720764389054403312854762048853863491895751453098570821665993948366376934799845479425935023488681976878991358433578156082221446257453616170042986940634886013633142864989661957513536571751236880302510898450241652216971824767454572845814657977724273820047068467289921658640952235224845033800108889066577770625152223963762235398080681023754185465669834172034946966475595123539822291981537634473416849689171422526838673471694035666623512151025710922699576037827613006376832822473305309932627541298045418174102411648141944095349253172606236156401725876597032962283275623071759132836201256040225103384791732299016635424208455445979056316250421986763186710480213736585903916535774107569444854871606794652214760798190280596156475653544520632611578148627453140280990875185111004955977665455658771019506315355257900310828099172640315230639432902720013490217305378926560631797479688110243671267659686783070592961905517072559007173741332879782854339058033292856179945219009528628937537390403879205566476028388051631707236397587384333489881659400053091130226437266805880916106283175266285334112026016830297803041379115932977129684303559155716157637418541309289194742141550285596872905275431979670757938706375107067792134193246725005892543247057593413600710504950797899510719356673445139439927463261411603304110866351556404260125321823346690592920799199490802623333970508247091481174928512039570005497200316163501443670664193010320833885256207598563513661230419589083988923470494432627166813912797137413529271421396543403259588147435666710927808207914061491516024073689772596947045127446391108281182493012951878074502750028314338603794266299605350522461902252641952547864082937235696661202387470429866266982624777643223576465806068684922632760298709560862277385446270589111059440377282932587788272668603712450375039908111118670367373101243150160980126190277889825544359250105305058439910824248519564875318119998011411842851409354956591378994381348820765838179935543334170387081159279661078286332870426893607328775393705548279281013763207637871031392074451601376020488024946523960722544598853894741699641820344038714258822467526178540769938409585337194182416109152613963827074534918264384968530830711195947411703074317135303830194268932059392372726335692031867614650541010038913622772901612287889053361367219303524327249054969991220959109802206585177410563681665895282091452085385582395899397074892346730035705912816972017551385914513906600618461513574924053550816800725107625464379077998091172603641414972748503903695646646303907026552878687065228192700020987256581391155761703522341586941126281313762743451195063884629902003906573006453566143558656678875085675613492637715127824672560077411550884893419588432098026466276997740430426814320353510386294533347888028308196768310776719699095526323550547977154725701822786733789695451859992891865882887849842847246588972692002582641639093648528970594782163177850100883910286569066353673948992192095964100354213018512015925861273620724348932943297436416676685660565293067550299210387531620439124501951293795697674085084664910171903000776675086)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [149531956736,149531694593,149534316034,149531629059,150607009284,150605436421,150606222854,150606419463,34059303970816331930892345110498464821979795353829271926546510495621340132921008625161,34059303970816331930931838023563908180176486296415038101393615461680425901639192712714,42269848960903835281478738002482699,43243404621879115461828206064211468,42270086674409139736314939791775245,41863963074673623860926996015355406,43162037289307330768059620097660431,42513000181990477314493308056507920,8762595218031459531729805416699409,8762595218031459531729811590747666,8762664557181212124314915003831827,42269611266746657269405941041075732,43567685481380364176538565123380757,115651598228505712549790953035593553430,132931562292566370073920231939003258391,120968510211652629891471774231115994648,127614650230198544068040666104337929753,43163225779453746131677400647472666,151547569558994949788781544544769545755,44217594224227918884573400583509532,45515668438861625791706024665814557,130279922101853633253984182421229278750,25963197756440607443559670334101024,40242836246231619887554211526120993,24528084718333848676723354212349029320675606281724077992184346618219256696642601391650,3008972354015863860309950145320856599872109822612749565962242149317951134664922659,26936753373896771997326899487872548,2931508511770125558515583161893,2931520601028285667213412931110,37159692081219339868212979138926119,32291636424574613711617968346076712,3169281252668872081673844430377,2614616409171798506208734877227,2852329912262680086762054227500,2852329916837526664636671989293,4437086614293784211702045218350,30830500683885788332523516058834481,3723878398533872701730916668979,3723869935610413541557664486964,3763492480381300689683561190965,4753961791930654664802058638903,4753999269073784576075503769144,4912455596463784758257938601529,3941850147122770305940413683259,3307908780684068547398021355068,3406927058127680724413459469886,4357848780225334956892926252607,3723878398533908756920509666880,2931567749578026538715247285825,2931509719957967308410813945410,3327718239459457803827758503491,5051104882929962842485103203908,4575714142308998702820923479621,3565402728330794740662689601095,3288099321908733349558586054216,3288099321908679299764377228873,4753999269073820613670764811850,4753999269073820613670763238987,4575714142308998702820921644620,4575714142308998702819847902797,4753999269073820613668615755342,4199315081582879438439014733391,4199373110022220940639400629840,4199373111202938668743985862225,4912455596463820795851050587730,4912437462133768681051288770131,4714380351523042100809141458517,4437086614293820249295157204568,3169281252668908119269104424537,3307908780684086572791647114842,2931567749578026538715785074270,2931567748397308810611199841888,4496476307207549781085215987297,4476666848432160529054062220898,24014927634359034497631122274653796,4437085405367964597072870512229,25962722379003041012127721604519526,40242836246231324739633639013783143,24015403004544226530929624579446376,4753981135186490356633856153193,26936278003712760627722096963098218,40242836263157024156124960578115179,38944762048520955777487549300512364,30506011840789484866328297576568429,5575692690974617825417313494770812951499970159,3211666669366701461346791100682493295813826170,354244615838900883189965544579389298300,5620457541502900817219817707998975871757129342,1484759992229295328477018051158059450253077572833777279,2452289220652928045791645445810241340337485679537575532163,2341300877963929563555027906908830953805444,30506011845625926320801142173079174,353584789282056866021444330250694629000,34238985495089327314007140776121993,252563705030931376126233574522846287500,269067353400731658334856825743464797174317221474045408672042097151227360908072361148192398,272548616055600164830173659383466792169181242044514822397362227003588699602928282098898576,249905249019560549562810733912290760338,495763044556224785682731357931948290967143552190411710333743142090465745475220,2814898823222011153470953464510555282019989,372203474579307724337596985681841821335,3288214172222996153545508918936,4753999269073712500876392699547,30506011840787713996916018015606428,1341079759840499971006083916684386130050996685400184477,2874788520043643710325391624171279861749406,25962752094399687247816819930994335,25962752094399687247816819124770464,25962752094407951443202838046873249,329669314667782341296265610299314706082,329669314667782341296247582706665690787,3961659608259324773984574412452,273045939292009951472099883728639363874166225490536500159002554066628564978756068979414693,38944762048520955687397962955101862,8511596058176360611410459204465703429362296482967327199110506799125158829411066117730989772281514,110356576607101797108096338201424233487612941473451,279013818128927391177964470706401213955371699300104672768288121789346478942906469485811373,1677031144686099795064038543006562897467056,220661827315512460072524664324437186225,904041075565377921909525143115272847847696676619228850,25962752094399687139712835882325683,30830530399283615249887734573471412,1039013190695334286054309735334778260486441215758764479266479454829393041725866352764752664247,1039013190695356518134890998563712100635769614397366677915250313886928889765885613702481614520,8511596058176239179771548644440782667580155734131646917181549659887444026279193335189380468741818,3211666673355196804509224523548354820213675710,279013818128927391177870091145203595482111879410798271084630786443411969368954784976377536,348927703855761219698350316338267920067,4728248030571272513877362856824835262816523973,26286993318060046824709804441835206,34888101785837554388288912159643335,204715715834672574343773432228915320520,34888101768912445249923409650325193,265862475865002155865607695309296113354,24015403003335005581424214561461964,10544832519685995402349798394182754131959970044217669392078,8141586134879372922817173994998779313848241154857617168083,204715715923870747649659740058528388820,36997412994932088985341109347817176,43486476661956663344217073532376794,34238985495089327422093531833013979,275035232237649098040627033160029028761308230204419489345107074628266693392854517972113117,265862476172013705378482625205320029923,27748455804794756830026510030837477,751327671079381300143742187551609514912241527158019814,34401264547527393225536329593558759,303082807254484882779267842521732224745,4753999269073712500858944394987,36348613619248819020188510105638639,5268825141150053860269454464752,341258444614200906683808091031364788934652587824748274,168821191800840131848027118312841203506587338118901,38944762048520955777469957113124601,24015571422418008684149211246237434,2236792334680145522460104815154305562980763455781253630969238278237181051061645545435047565051,37484250253796350409202527539336956,571203542324513087995411375136069761076975203979999765591179116787859725615657977023847829249891868514046,2901980534962489597410538748409165874566911,25962752021863252519134941309998849,2931567749430542671314674816770,3049099504547007381474554782094345973372675,2931567750906282192812317611780,22068687851214777970012093631698693,40242836263157024156074383580239622,30506011845625926320798943149823752,200732819238771281090624943554426345229,33330803136231683529297546895439666186634082714989256126116850398718328567951854573328,1030085803425866628615685379859,11683460271360928952060639893886742,32846217878076692027909920841692345272241658219461802924182947511440591223666890938135,33330803136231683529297546895439645231988892827299003562861950654646423151392681531161,571203542291073097448546862606201476630013083947482651648506931106756829927142191675636402563105999460124,34888101768912445249870633092192029,109803247390,4282233123276535247531950838859133605558687519,2814898825899734948486219871193763530479392,449627134000731614068946559680274219153469819782161970231378408837060767422243,3971604240612295381216374363941,36348603640774365979214356245157671,180786690877151461277913056608269047593,36348613544294975266037752501409578,285803329829580036330057194135986018094,36347989618887069809970807240136496,24015403000916416018380015402784562,121319087369427989526499044688662689905019254314804,1229735796255624069404509612509111299933703777942556765476926342854156773958948540117152958563660816881464,34059303970816331930903866053027491937911584387215156308360857120965938863130331748154,37484418636611283793597867063973691,1229735796255624069404509568023238016072287948649378962452371807515991776229687861653544490492771068974909,200727545634048443732645679314963470143,36348613544293647100473241506715456,993845963730354090201080174089524756296421469681981249,3169205089899388377286107469641,24014917728420868575359661779752779,2901971893925831704530549098773975979366220,904041075565377901303083763644125965554756691874289487,36348613544293647100473243922863953,281815159054502161532197105640876185426,24016086405474498940258565040117588,24015403015424706445376282910922581,30830530399283615249872344632399702,329669314529122173022133540928552867671,24014927634359181999515119844038489,24015571422416532836517127920326492,353584464743682867896637870471059150685,196739779833647096794409754901029820255,13046170502201543743410023302569245081415803335084165371746,24015571421209230582608956893566820,22068856289649154070303106226591592,40242836263157024156127160138372970,252563705030939839788697532302248220523,25962752089563983933305310782461804,40242836263157024156133766066607981,24224542703923578509362569207204400357102610731127815600209210171318137189069640603502,949721497678297567017312799471043024354450245350704452726950952968780750767134348787185466341480595887986,24989711416483701102559725712349044,26936099727048771907200412662765430,24015403004542750683297541253535608,487093656700585582887724140701718902263125542491391062947515176825,24014927634358739277657348667316090,24014927634359919941346655232825211,180789044280397931634582743388680099709,24502874167286566609022247913330559,24014917721167018437698118224189313,27098200556015585089220392424806275,34059303970816331930892345110498485776624985279633808446586280052370417674903807760261,348267877318712142683245419468543039367,351586159847331051444157930458828609416,1039013190695356520852412791806181091393079197201140982386921784362464983899963172202902624137,303083537579696610674488624275496638347,346274602856122751956330644648507905932,359053624936848659371366287,455767690506018993347860371,2703702151933648721566110947220,24015403004542750683273349849847701,47597880613737847998458679741985869146508270960964973345329612802663815066,47597880613737847998458679741985869153819430585974083679709030579231430559,3149775534528440353940995117980775081634468538339633565564135647224384583758157729,24014917728420573355390289171453860,196739779833645886687998519554443843495,2931567749135250637747737106344,206045106109574001498440136028421134249,36348613544294680064089377620137899,163706025371166080703984609698564168187927975172014,3723874771756449886640411514800,24989711445502495691963888894613426,40242836246231324739686423089125300,22068687851210498055109441380161461,303082807254490927555939795688977864630,1484768754816580946555054341132087982547092554900740024,22124778551110341348594926967725187027143399356,38944762012252443247195142530570174,36348465030176330186136438178617279,34401353679211549938480631983675329,4912455596463820795849171539907,19983809010063978008470333803460376989959362507,2700778631646068291820592459300206359779278,269412849394183482057630422354510742272736904391792592,36348613544294975410161736666748882,4437086614293820249295156975572,29695695911199014045085832713803734,1039013190695319447478446811217053799611637131149058213347609627017317769321990398693768337367,204715715923878001794837172006498736088,2901971892952276043554826052449351789287385,2901971893439053865579837921443282954590170,329669314529129429971270148265547831261,38944762031595994230822947792099295,24014927624687332720740317417150433,24015571418791378817263514471897058,281812644075325390720066467934923659238,38944762012252295673268945161787367,1039013190695319447478999112697641285214027049241180032965216650084265208775983434955081816041,34401264523347696187571032771794923,285803329681024809187524107456795088876,1211771632513104738200395365219741630786617078870662506909094023342968665255284081338829744135650370033646,40242836263157024156111775565617135,3169277634155644630609611986928,4912455596463658604682418624497,2341300881777161219535163002560616954566642,40242687687381390667784777257949171,271180036964461581656105927390750480373,38944762048520955543267370710374390,38944762012252738377101307678595063,34400759437766595860423767918647288,4199373110760162767775937894394,40242836246231324739686415571916796,2896650335486922270927977336381814061733885,38944762048523317050800976669186047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93195534181195061228481800617043028172217112092711396530169451464046559459489813905555076856400558709781039687247922197578985535022917250909530082533831201546407059156017379520816117039696627596009763712964829313023646531075328076277944999867608130120669147608512965949562214625791402576111184690303357803808656065972706342027880958641270644767056826131156834359001846643791370728379478997932014959184117890460425482144502166882694147859763781991641072173333219724986977864895903858567474411960318414688003725179933714447315186938941460086234352072782866538717773455527444445410928161853767448775896155945896378367640504883005188316179803813597682479742083496900031881379873496115882822339123909728758629998630458627664028683970922440819066101044394833253517161292335508324433773890217172053651656520870649488356286224682942106736628780050747569968861306493247692902560619118727824235728150865874470771630340860208454760152895911748343010818523264943029720484338525847642374333222082300625020093859096499145138069813711124459891897607500305300932488089372754094303161887102908196550628162959117281852017069539348187588055294985327794490308065543880241320206787239916557403536368423284017503583705436686822849895652815861373033305688636848282209777999824980431082041517757131912455113446550213034692814521702372262054958567562654120386439902982087393113778829100733423956394541944001965185248428544865684674461592918996182869225273570042344586412445089225869650528479320174489763788956548476407965484011612264006130211624592431079742180050010721686232645526682880547770485207368937652480603303367701911873578176894330897410071514430024806744302528595106269066196004905200716945973896838864978444277170120811951454163346049369106293682697638194225091908496794130874448997369450743299052837909413339735684601862933981865542762317347205053800974161931236415954512915055440211505980525430973379451839196357376563863061487829122958662301394537542038587404003452257300722829457087580836512763810117619216595111615368337590950710226592682048496994949388648830169428102621380215272181394466716371895028668585290578107345671072954376336706951769378126318369401567368475541675180822751215617751877047782545314387336579799088688257302064203357080551208644545654721145222280814986709655328712955967202569191120322320899403690989268306754598444208079851129790375385986160592448445407759580668663194964353946595694652628818857780879555590702483323753813516322738537513498940437360739473051328788660205852226078949240781191603506015402307289957360959211406475394837261847515656541681240230273032306906762878182388474867826299495054913930496303938498262582986985451731712120407125909366698175909950639452999510841390103124734640112240498323676274811140381899293132793395876564045717229707831954367945897678681028013974526179706620354795741818516265828506348306073992367800581618580372968473351790500577296329393931377433306923682004978743699150090062174595252926994754787677026223081605206095450432280698375698434663922578114048731757022783533205979217830519227091681126458098588010740550278221309006763520618192252722901566357628168580144030768861136701971735588573386780534386520146518168686211099362525128340941104084646185154003261554214499251494890044953551711824295527812701169508218674826612668517093156039653089757396257297648028715648516797757208819380601283139047364522100753339958768974825698553014347540894064018835089061783811333638777289052400308099419040527048395470544130314486139451544551263548812882913486428847864383482194728389871365135816537243540702863138299326574325234213509372723992983009537942883458762504812050530535691793283821311651849403529259609590900451108277065380546616604087327815060952025483085211373198053544361677136176494382374568596385501196457339481059289435760203754196037883916554503271164819205040792301554403023866414685492808016318288520641130511694888586382766384000128041754732711848733426977229972667235808937196761341034854262424992915098786324281837841603239020924009358985347706121682847701513515074723655279046681501371093076688280413504631766441329916208586919853641982339238084530082496887421150310792037757720594071706239566522195724227631254122945538905836171127555386)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314529129429085700331937922979842,271180767418438420582623331999615293443,40242826342710420034693485685020680,1595459957349382108992000183049648198050710214917855241,4753998062509238274873430644746,265862475835275876673440246468148992014,372204529363633854591404245344308795407,30505982130226771129770626296584208,3723874771756197643273661880339,354244615838900884223001227105633671188,4753998060147964961446329063446,5620277838513471104152997434859958932336875548,4753999269073820598275452966947,30505942510100884917547477791119403,43833175063368401721388,42269383506330724898931301593290798,43834058120782575769647,200727545010051708318298544116743772212,43832941104906599274549,4098382324281662213489744089962587211085616168889959981908031104440667865282418744,271180037271470711399096540311254210618,359057019408000589192337469,274537909001239311398795188376054075529583066647704213267124082911161337590978415601031231,359086538053597608091555907,200732819238884918937041060379077351495,275035232237649098040627033160028857100854834644439162275196606947924168200438772229642312,54886124755948683357989781932550408031607801660586011881960656159563487305,484814970777868088527394891,1426203646406363384273394833484,203381133114390030497484927101755824207,36835133924361464179372770690439248,3169277634155644652601455581272,24016086405474351366305971874011226,2931508511770089520916028692571,32453915507237153225034192329906268,5268813058533514346204580943965,5159845313771883211573554452574,5397655544949697129464526444639,5556111869978225804651614345312,5159816296010221388152397011041,36348613544294975211994556972963940,2931588308253061875310080956517,2693952182761000181303219722342,2931508511032147689380639905895,34401353679211549884437436455229544,4437085410090421160731156125802,4912454387537965128235332671595,15578039514540277747539672810264684,1039013190695356519947565820857630014144432380478810959918797683184929648423168956697549379694,2700778631646068283358111721997798110304368,41657524977319446616675792362226858838780171884659,69726994912660289061939865128914765756466699410323728871770314030609343609567671244963714714127734900,13471261792859105785240637401434445707944925301,181245116238927652401969836634248923741556356683895,163706025371154781616953599482190788302644208736376,110356576607101797108096330946540970069349691234425,32887310717063413337113088666322112093838343510141,43829788191502278695040,55635704398676391729281,26773830569670458164952863059581060,8762595218031459423623622881810565,8762981469831269181649889574099078,42512980422099431470921939364714631,43162017529416284924488251405867144,15482503037085149974440180861382693351948585718410437741870376756848169308119432075401,4728297049178066305686955455784187424462182539,993845969037969559076463646693601009167681156938832013,2852999147688681965806855161370389514688656,2221506863867554576318773573476815794346129,37484250253795317373506799905511573,24989711405600417246976269611571360,816266684855356385241254212421818348504532239807242814519958345895,2700651024622558960846742299249443842988202,24096740695467087333124574486206636,36348465030176330114072247071152307,40242836246231324613532849448196277,137396497518780178539762849709878853520724176148663,22554891214652225171886366141913272,180786690887057399443330880924664699065,30505942510102508519258547728160955,37159692092101738279995128829876415,4714380351523042100796253968576,36672854840491326939714692990802113,1039013190695341698560143687048819976711956804275575335792006736931688946166944477743272073410,32291636424575941931260861657225411,34059303970816331930940071974200797904842590620304602701889213766786847857805406673092,338973829469026675722925510864167442629,1365044001117487929582151035854289045704156441517234376,11182440457154461119136981285411326733108397118503178574026,303082807343622610384487175481714809035,36348613582981044305644446177335500,24989711416489013764852949767592142,25962752089563983915312908680468689,40242826342711010330506043954993363,3288119873500074831258585700565,350923493198474048044319940170211465431,36997412991305459100454209546623194,9809162813379557668365207738423880430771185112591521814747,24015403004543193477223899436587230,36348603698803543262541502466758879,329669233399483760924227053562556225761,2341268975356205881830385299460412090521844,18056804426209638359699229459880666240025270669260829654618791692916179435122739169793287440996599,40242687687381390649757184340433145,4437085405367838472092169279742,36348465030176330060011458282920192,38944752108731538506212998047078659,329669233399483758415451884721966323972,7761601313766861523192528911591893611615557894,329669314529129426576726971729453684999,1595404420867097256681728889255074673556724579534215435,32454083870705731396463146419362065,40242836263157024138059985339193618,19180029382980763326010922409612572752151484691,1644360053834124854685791491456983064058133,9927157977628895532514114170619759731733557953945603079347482164248422204581379023337741129516973005117856024,38944762012251852897356972601284892,2836665593832969147565469073300193905350941,20690444829461180379040253386299681,489430664676059056245504819689285671006417849904009491987835305465032996198691,147921341859509357746309286074419944606616643439499951178925994937969783515499301716035308935926159653,196739779833645886687998519554444138790,1486468370563103889895195782924636499581224,36997254528934768365829399681145131,1666142772828292549905123092986169907058988,1220808805828762804111795200629697036678650803001577602960958012043130951767269319973902416450192668006702,168821191800840131848027118312841203530778204543280,40288013329350044784945,2941563158437869562961677031736,30506011845625926320794537317669177,239227959216144460578853012574138355098339547750700254668297501742194518719880903681022272,120974352219143707451026935364485290306,18724300374934922812335197131434190462001976012412644874224089714100924218098819366048720836008266,44715231907040337172813,170161873746807304459255694329128425806,33330803136231683529309067837968672347920681822570603987891427467313849756178378561872,163707095725272496357966734084392388259893162187090,70000534789114558304767075825269400492147068498012216444280548309295860432849996349731617939266115927,38944762048520955687397951949019480,223313615651031288029880780633440088215124950925185127710202654481613414815479835663964505,10544832519685995402361097481243455565282529632310850427226,126832664879804262799366795872367362032125060101659834523672911134960599536201642263615837,45600675622578395650402,44461577443790872061713877715687779,34401264517302919443476703504210276,341258444614200906684619427034428554374291904668997990,36348603679460730148707435671460199,4753999269073784573876480514408,180786690887019920234345788377034660202,9926833213547320628315499486231435512018020164741461003284560620289539206489250909311805764574583299247610222,8511596058176056913743436277476606651731282937304231885933324387769482810730699847216766849030511,350923493178663382704348382329758357873,204715715834702797636837746145348458868,117294695086869232311560892440361669062061644159355,47371563053654512605566,3773350051625434138254670109056,23366871025121762678820335533169026,2341300877963919657613614799159279945685380,2941454345225658593522458630534,285800165773683075890510620397005117842,4199383994044162475220502616469,20690444829460147361356703228959129,38944752128075679929750955316222362,30505942510100884899528681235126683,39025881766491910105069208336800158,133426551199,30505942510100884899528680966232480,904041075565377921905630841241999991822377204750490018,19554342647247642038417989949462948,30505942510100884899528680966625701,18418567331989838239479334831397288,348932491296809660466281005539713423786,1731607412549192979399898164144588186227753985648354579160405881278790948008708926339108215213,4437085405367838472087873821102,14767376979867085314798589668497840,33103031852386599208192030580414898,25962722379003040868005932969007541,122688936374,388068877769407265973049784,329669314667782341296679943664056048057,388071239078751689385286075,169496124003323445779546238960107166140,281815158925743098524559968990955739582,205712778838913311648423129355998101982504283548446366685403912641,60127369418428579104744267022968360076916419356665090108867117961667499154923156414502669080444501117331109845445,49585583561613530369239889430321652476814190344950044673216419779118012873,36348613619248819002176310619412939,1039013190695319447478446811217053799611637131149058256909734118878473214062007281731360954828,38944752108731390950274806880147917,30507051710422484585759212840917454,2341312180296284739086411122333524329667023,330042799611146500409760208,34401264547526950503678560564976081,3179084428597937832759425866194,14117795170470465304391943615158739,15577920661409089415911617509562837,15578613939272752863787444742396376,25962722379003040958084526076074457,13247584645229734153758707199827817894684760543,25111423198109535113332885581654124277511383157483258131880418,435153122846067089641000186554188230671803760539331890616111831418295058602468,8438462922218652144573797151906277,138253748573827632040485981406441773542,4437068485128946540528741947879,3763488853013203693685460867560,4199311454657918706149969074665,4912455596463820780448492329450,3169281252668854067275066939883,14318020388176185384215104365935133688061860332,30173966186364873789076458360702996677128711809648705692653523802201429503868880296429,43242939167307185742983270360062446,24502874143112625009266541457873391,40242826342711010330433475649772016,36348613582981044467807019185248753,30830530399284352705286530546440690,2069001871613459173593639282677774916884979,16714508171728172569941815892154868,34401264547526065005911029542263285,1039013190695334286055082798325485471507218427844609317892768409180227623599330979482372053494,25962722379003040994113323095038455,150108592584292369792120826146778739275116906223741538262199905612979533025855316423781861204491147768,141578684861917544822378289598755248633,18724300374934922760443149841348032019421994089746797104828042821905137546712187650051325714504186,107066489577462889866352630024235140246282740528980237018569211,1592550110132024382740481360176909799977499658362657276,949721497678297567017312814320474947649471082233396231330502472468365364666997335413693142606505638795773,413046755310814839438456815484394333870361783832884797891529513470,64484862807928848371562462657479841267670916762348088536963583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 188322489985847030196709607618353852047899481357056522843820643462009172214066875305959697932915260461426532881447768224194191220485473829857682397269966459914328086932041972960289237576931588694388066383562171999612462209784220078306700873933634805068803931256407309254346505951412307271961018035133678187877091336196172042675349490495511870669069269329298611881294317237187653599977973971881204225868912619542930397266404831726034679149839067013758623610654431626742827799802741796327471754811655673743357396686958364323563588011693787478385582612271101795978855651066766590616677560942584999538023252347689537040775922706345300566309101286723513692042201331925604966975907291695026665922828413586666602885266849305656650384802045114457215103906555333456597394952267439548844866135144313655168921711602773824103192712030021382478603265183198250724140405372761836684746718576870844711915948629456274231823728088491127515027293889996851786648321532560230001481918968501445403654569136635964612215893539609664505608715313048373234216898822529908349562541245506415450258909485334340373186398478150192010231861603624475123749047326991714219975767494987991060343912738397917626951703877682508286719609553278835085690467939293017979153588286175514795758435310358394336611950536699200770407895341873927801462617621969634611557089319497500460004282979434600556866785920292827259405479259371540937417850550137391919743911880862855183503321476109620171261159410984154539702378558185037826637626394244317226885577749113706866685427925601828477116545938985849516949253044749186658111894105737394601072420140956637894714017864426553448585036678073140122820637252351346162709886408505222447008271231752862438828482102856942781904374632072964830288890621271294012927169677818921946379377578496302468920536089016912824781819234045106344874374273233056318830686384449297387441175134322266898615891752338681320947101149997849589372989782852915588881651522808348027747425029023726182661943157419298007574505177501676643855799838971457815959778001200432370890586312480211960185077578374155840137428268563134919117437470963548754771889569147634691126256168107469410825484232736507012103637127049247472122164855058103161320242231212692975953220036295454548992649069085610189690627654491313958537995980032846761882406109422938029584447451473802306793030281607574749456676796558967196677664202770591304010616111922216671672207388545161667977865229394606724588349934793246484257317365327831633322229596742642660253443158289283601103392763467343034932672038072393031089402269557120742910421267775977930636039729813225419450246633618398200126528887180538527313285834963754922199880746168442015256602319504060206300045925133012125057440974578785106395037683407954307448994366946813997441924273070740097919851655836997525659982532137048276113200301145763904248255847306314435680558408477756215385754827804144377644188584803812955521709785331789916752391494111991691577321431761068640915844055155844138104882726015095718514398134066308873389717926394818744419824301455209300168043224819177147629391839978397740110769705589916017723028083088960968921058227702399868254466994706057426515458976727855663573966868003493887975028673279227121272130924157421052469192192427197947972710368726789021428786249804174380999910139470941999194202377689386052931440202475265109542884075721326783637942236347042608791298347812019155808355284362780361343375778425529325364683040266752619559881987923843355932665993842324746545003668664624118239265978167074213220335582800468332655517348716621736410241423835864954235998188795226756968871489032691251420438176058032815440680022995215621687232395043680224539865733166774932701238412834324582164202666868722140710904805813851638327286516326483479675807469284491245590188731982390527077062429322315671943103905015707917907814456330680203943942653368840958445029833447101055755066518035760791749365027285792134145492223056727468361850514462135339783705025464508085819279266449607524615927627722038166577427889062285577054558771334)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [53119277691170299028406484431807489508469158138701282589459632181703252480,3683345481733993382455622358484252524063563453325122144761400077939143471769590273,5278679097571677947133996210690,1617136797513395282441248437478981676145155,14318200083846341834907335207573727594965735940,528259996122553125861043972448402215669221564191593622248404130309,28337225423931683936775,26936109663212002033449241367943688,204715715834671364975213941032007899657,350926333013140101358080030046031256074,298432375498538237910987583213830314509,2535573241235889011043306936848,44867215732343000891353458978232849,36429743257668148554839500790962706,8544987156874335730562387185567003406846384412698691926375723607025186344075323947726834660448787,2901987845635574478656286654553290894023188,30506011840787713996916020431526421,329669233399483760923632574006180616726,2874788522477691342063081152862347763980823,26936109643867417779956117622102553,3763488853012987520906568309277,1312278361224503789659215351176618384300599,30830500683885788242392149883525688,137396497518780178539762849709140767549809039776320,227292201542309580394006947768945104588584639495474935224314697377253590683712766279588427,8032388858218151860399957738625613,43243335325048703648575686997056078,30505942510100884899464909291297359,36541956938209240966662420811063165305217582471761,121319088017330268441941222807873188454673724578388,1069699889406013868998261840471,343615579006593158382684746884321712728,297767842590622960051455434775854488153,83086567264701361609020360454845110901,36997254528934767284824751355370103,319700023431096891877448496178315827833,526621118983038332557790622009090400477804920790271078684208470651,36348613582981044413735236354480770,36429733317878731373643538887613060,169494825681491787930001050630033709702,252570520663333108910138647590993304199,3723869935167475473622320814729,11182308758318382635477956211603936689588514925269689834122,26861702229149930003083,169496124072596100183526168575541025422,27098339224645602340967028900698768,22392612131991309025996220290669201,32291636445128713828308099138689682,1039013190695356519947565820857630014144432380478810987144045492851576557238945165359566985875,3683345481733993382452810216900806403305186650036614910412124857841186816862362260,1959755441898655414728589891230075818897457327131608026026209964914403316953434297807726713496,1742330799044265215870626412226191689620121,353583409939485615975894716311383972506,25111423254985698341095803805211146194404319159180538088331932,3169277634155644667994081368735,24015393153007870083274670648597153,41657524960963959850114272443703956408225908234914,3288206918668078465772071295651,42513148781944774282639325645609636,64484299008208508026336879439453509523119094082824994268748509,3831672420585703273945420019742591548696688969573855614466540440085778290398534370,177735384003760520365056612203318711447033788479850412985051880220,1725642299476945756775521221357252782908120628587084174863259559631716,169496124003323447108306287448609430478,1039013190695334286052432231154090796097600943027857191926507189923124727046923018004368301040,3349219820089384784086248835479248976435465506790499865675393728243544608122181997673733746062348231129569180155004427263]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5161154164638165525123814961276709782744861084182516056419910197675418852883915991564351978636079272831763366807312713839735399068742941349854025277886835860100722493157377795782188119205901796858735741464711809027011977368626498181173300869817057316444182696468299961188679700378201302887035872260948163104805529091611501871078455038798653196988306081922050201046346031005916529504386858825149623654240776618207955741800939466442105824604526247766205988176394876825341182866241509270056656447770196336179954363836692465171639916600712782880399838095538903579335967187514439886012387247007735973073602416086259526646674935321233924932346834073762957879201313911306078588858699450564281730492620849900369005522839999380676697543405443668776289031927501135280099257704050596035624411097026290065187200005689036409609375746599218974941658499956497393243766053643804722298157611176120051939781268668244831179805886482039992548950363003034008795859920274850360621456997160783816230737840125967870216790009680175789426927504697076915895540827071166353038181398393073791539685043357681531626339356055932447748721257701842859031995735855895366081490765585316857436392085466552829828847266091698726676251696768940721025022267542622163473267486542360828529341120097726176470823958434410718065008874568902571859123238401704611433702684594926868263599283284803622996450054684756981969620996348737012550004017110382682351273668515749093358330561978480719707134857070958371970439758980321767471025682588997095285274429281957190973447209751379189677510391533037958613916768875995682663455456415282939243484538505287462873238471252768105076760022230511531012366739402479483206150401569758790967198171020542714174274474433515624246792115479754124094729919462461986554951814500400505121707008245669918042818837911633928716656191981398524008654335652141451325485580582635794428350320381384212541772740848443931698196062885948791435656070235700116341477606429621433828950994941988173386531659986768540232348046740505869950163242023800797417641710333399303424046076245034884920203526493362717917660389323030333916341575931960622910255288911517248507146395979518872884878437121667824342000513749814430808376097942055884344508686954978695758382208625295911143126861023648491381125350645104615598325815987426630781467877609828951050857259989440597729819585234487311248146346536713968433693941780669270307183488421324857611185415071113765360276983567431069609453922901055168961601004667900217838247457656647849125655896836184190984437496096137392143933859018267207608252778356876406562509400643543108386065153455456511328620382913042224025419685725153968094690269697480824829962766166206937045487976143806054704182781217713272476328559414755760073065801888107130359978676746265764114286029122705206674925933320224052420085273772357506216351342907762897442310343661986103141404676166433109676646070110579397835717243259810967270698489064859016343312397241089888409830642119678859204321594679803607638620391395659213998504082991124152458812961857328457630430811011663441977412459101154725550435748735152750007656292782708764028513937149290386)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15482503037085149974412206279547375382447256789026516555644678919361864127796746492989,3288099321908715335158465961023,1604468655895298476043144001929475386166460807153523779,43162116570670403235581058788498501,43162116570670403235581058788662342,230707273439841717100325311376834403564616861933164035833147365432179088071794,36429733337223905994916610151193717,1229729234503449720368311358303895483558701308597827828260844002636619885618326076297594334402981403303034,121319087369427323371008308165183199401885728611453,265864829109788672645582608886605028479,30830500683885788242436133570354304,3307908780684068553995091123329,354246563187936337726579457820912327810,312388539069637331913352153700063976580,204715715923878002532706965746575613063,30830530399282434243902862874025097,24015403004543045903271312713063562,204715715834702797046487874998929104015,36348613582981044305651044321107088,24015571418791378817272311907097745,22068687851214777970012095779478677,69726994908578258965887068189233578690187144036557940875061881238617614821527996192031682010264542358,34401264523347696187571032771697815,447606166437974528901801482594923707482724822594568421091072646299,27586176753566502289896292148354206,26936753373896624423361109497650336,1365000155354635249832906397798445094540284976792214689,1484780446829603364548063131018593270908791478887554211,3308016377443467717804030368932,19983809010063978008470333803225954513579121829,1365000155354635248503434399046173631640100573104446630,37484250257424161011815332364721319,196734181541973276900448600354816367785,265863855385767855564563582384811285674,38944762048520955651369154661358764,1287211732447286754534100815122849225521768033678695598,53011559360856856585287904925659868458708321626127177141537484621258038452,14987908500234443899661822215098082563570670773,4912455596463658589289255050423,329669314667782341148691644515498761400,10544832519685995402344480995411874415589267173789083835577,175401428183101427229613827673078337083423846735036,1484751216796856741836021719626562350051278674062744767,181244045019147552061730814147784443644002267831493,32453915510861569230414072198470855,1111044635675273927328678568293799440398742547690681525863410796934689507650985523374830297811535393103050,34059303970816331930892345110498464821979795391943555883331380308298512258344634719436,24015403000916268444427422236155085,561516921119457260562031938374681372328733033252752674744372301145220460247497648462895803404859549496786553318841562,265862394982954168886102676221156924635,121319354978374359577964099074269142554329829448925,285804709508816567281951479211538980062,297767842768886324823052404841415875807,36348613544294089822331009730649313,329669314529122175530890734953051888866,12775265998220678804257770508992953493184820728499219537124,343615579333458902830439810956124036325,22581427135289880747239,362783067072744467500974054834937011666865003848340462980361155238219377712361,1236409098216937038785345046812613154408088106522587905663758564559857131710740314664566899603050904067311,252563705030939839641123597313348869360,1256646908954332454492092110935390591782325618949279728111256249465826234697589211808154645181739691416817,18457473108456721245229465348325654215229581665071613077413982936102679765734847218216622705089784,3268310416200443119517873315066,34059615223571809120649372414664527528907191217597705555831033400159933699476470275338,197402040834368852134777561208724888847,121319355060043456867103957465123348651404796468500,197402040824462909541636712063574318362,9913353851761168722453922016847301741504700355501173732704362182570929816637731516288748390292955,131518363181430353121567267329301951736994802640227753927378979885758670353467576226851653377384521188,2177973983284185192088931761632634967268837,110537634605107367082340681852531197350752337123625560218311625785414745152632586606161828846134295449043108045621938682251211099310534008319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 809243402682036858237845893456904192615137805594674769214594271848106393207850177381107972565546549787352175491734309394356510781099564476243586590973726970848769562182001618321359280885813473711447382698416565706937701273250129428594825898858782170001867663685676021690061669890926439652939513165602719253503634359095055053231690730805717726170970606187040022989707074346128654301081798291520735473324481799787783419204370720497571711047483896879589166942764934755846435167727162766713175092989238725991903613072624507451152848438750286667892162005732059321920447387699645110553357593192504761282224166024414888755156472713604733197530733063429833796095879920776859990413040388685048473634009481633183929373711993790625400062418263686115033800432938090435142962783614385487630664414258011636567151990147730120479032237799410591761868181543142711751656053867530569029151128968044137531595832217166866094332893985226815232326934668834941341249560202813780415843196859202965208643752264716118335289987021348722276556943488085704618216730754686784446249664216501254237559765629361283979366410572744498218805189014306380033474844344227292765652660645518739756852933487034849136515960333872442508932167968063811635383291961585169196044459600654087780214386617013571191404504187950801362304702330130970572844341944756123468912817978445779999654111329105492621985961895868324813532044375077774509076217542415743405096248581639164294771986640569797025753239240674332512710004606832257381137427234529923304351147512584541009229972641653376272472434236606834533887520933117034406153573305764362503854301858633719579849030152488059692967671647538978649513533548369905825074713822597923419716234340788343924554734987037151354038120976611338137021187160637143165405196846902407756160094512091838271528332047673712883595260402855147936413814347233749652087168498544416906052751473311138017880786929848935221588840120447964697664840988261435578976416549947240285038833514866475750158366320516501099623834809431383588703944308867318646179173141016278297962387780663938419158514026884253509496713849811299667138565856606573966637321269968640098610331610269378925073538807980124520385854538353422617978606711451695784326261164435780174209840511708342665846082881676240072229271805666618028451439917676949459921809037079931109516177764067065062236497038622364464694743576219850573939091359187494778747679834047940448608187548233947842309390805654861187599582119176301671758203302720709818010822336379822684900764526538935649033415583899370947354182449880418732298796630178139021199604159983381570639198616366165391093367232067779560448453823444888200850855474731567250558432690091450780732703892425491820987152687221752692872644210196244446590889415135347610291492475322505071121743230085378274333690754403914792045127294818161562602280157406177605427900000620482277714510454411804556480740311933514094958456475672981655981432272142419450031872874734480532972625180665302820838077162915943669803811190758876825442481098524210894312144889611664651292641568370368972108)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [268702105049302958962731386653892358264775797232828480364270560199824541589135,274537909001239311398835669438087912241805047281170442364535616300879105581784049739275920,150928844997184697117351690284742816700206067715265522606815934268562332288868169829258399412724866711,561523234075334112245609773717041049359510693772900795505935305539857367943582232887259914360954173061914006183321279,11182081272665484204290525920540190783038556714446312840997,9913353851761168685400451252239443507991051986300890096645750484503178586024985260760579612712783,2177973983284185192088931905767614252425143,665273915421716429789597779792809183214334289807715091478181058822477889671705781220913162191188728586200,2177973983284353555562970637712553850806233,33816781612043592986772917729666989183327581946440569867065912121744413109913573892065,5618776605759112702027901807895704831297553612926544259825562384369824249572023977124287957320897169462227920230379790335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7059177493431950449873171001961364629763060823274205558514079645098974094981382377533807575451046165643123257135473908672120761845092096481008624478975613759147517253811221580547516452458843903718154910438906899587218705093342125095093127777359434845640498658658682727712385411320080113270953564718921206546757492745567491847727049394167129276894360627118698470545232096938645503944764411162408798425681655403928356004892639194275766015532900660406410297554008155255683022928586257740488447326385997398925482520351884309883409604146940685919737612950147283820715234270090163776253379553704412006324101621978595340474544368914802995609181519489425514349399537257148340563709704846481460188859172518433769280329749840767308469272836138195557467756305910419557248569522749989635358441790914946813967273050188447386408126534845877831241902524469433237391351388217726447734384228385659464128202832878696228261667574378059994984174891515184469073584495137535412572135169322255744257625855152429045453964678976427564564977425365264258005835473951123207909526992781716369109736241646116143789649681754813178979943463652197681808039416800302776927995891434569826876919823527622576998053305052010534746314710799120169768597585708617247212827815741800877371779751381731582939497824182012338857263057355072757010156427935584799018099631148052160104292635223069753888387845896176617380226963277622239470927470947894285652924282187787534619117890690793365592860298855566032594147427149330020338144804756060582298462857476637954383744257611590759636576728383790539924365261420416832751857981845663011682625686049961299994779132596235364649170987354242719580853920772858398537039756344832246662979375482800208700216173640517716819256208050356508334085698238523306759282216404023235003607744879691991441558706310935674993946072775591892386822453128899417225742283488806341943749626954871797457702868700494689657455427902315520504167029343419461060967111166502230053886465891215423661279774744503635543988344604309538744932620384802648744604472415352117918881415727122309127708900997334745231928337818836643168215034592767741738181626619459356634124851146146961390788809039127566308440559824234272618890626185085277701444972660411527520585801817712219449199790473712539037020774191829430228559271407447996345872122837596331678135456459797210509859910404242294724093857952720490702806425272014026838641606398385046122537924420861417134552527957896370602994232866932097480980629120338348530415374766167973335478498813318384226804004672804517918057491539831644653871082780203570355754074354636710948649414950510416223123321911002883557042661072098393935098277610641090126534984609995156522504661693518957506015810544215816826185511718522970938097853276883348)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [80356661767205336419247791762621884832238187176470805066391596,36348465030176330060011458282430510,121319354978369705738495913740304025377330365046855,303083537579707492335030861186820481293,2482860339852963777210343792345518354735374,26937228840794701398171633912553839,353595011656118440685056017081438380401,18724300374934922760443149841348032019421994089746797104828044151133133331628060553858385994850674,348267877170094058631378020885573542262,571203542291081249072986258221022827847342842302904132587055283717624501099006627508644296169202827501943,571203542291081249072986258221022827847342842302904117613240035349289064249750339294813740969905803600248,571203542291081249072986258221022827847342842302904132587055283717624501099006627508939606223762659320185,69726994908579254037229767849245950664958843054553727122443271938186584577096935370539713420930949498,571203542291081249072986258221022827847342842302904132587055283717619183943594954893298044840910394597755,571203542291081249072986258221022827847342842302904117613240035349293716710034481037616858698879091188092,69726994908579254037229767849245950664958843054553725294584965251934554395911093836059769708010905981,69726994908579254037229767849245950664958843054553725294584965258580694355023796426012404325298577790,69726994908579254037229767849245950664958843054553727122443271938186341217897088639344068937222562175,571203542291081249072986258221022827847342842302904132587055283717624501666933908287960944494969809379712,371894766299308827985840430106480594790837895573649655682761165097444271085826533727356626255874462634924143695470977,371894766299308827985840430106480594790837895573649655682761165097444271085826537715770879398811272499606691711656322,571203542291081249072986258221022827847342842302904132587055283717623836890686642521125448270857870877059,69726994908579254037229767849245950664958843054553727122443271938187314823075665490939629401249259908,69726994908579254037229767849245950664958843054553727122443271938186503526693937866309932501279285637,69726994908579254037229767849245950664958843054553727122443271938186503467270397538586567696518848902,571203542291081249072986258221022827847342842302904117613240035349293716547735584081188937360265470648711,571203542291081249072986258221022827847342842302904132587055283717622507257012950135130088379187606954376,571203542291081249072986258221022827847342842302904117613240035343847869611303680705001759570808828699017,571203542291081249072986258221022827847342842302904132587055283717630483274024766947221126921845962023306,69726994908579254037229767849245950664958843054553727122443271938186503447458519140508510348197863819,69726994908579254037229767849245950664958843054553727122443271938185692111454247187461310518185271692,571203542291081249072986258221022827847342842302904132587055283717624500855578092137609819237791475802509,69726994908579254037229767849245950664958843054553726757067862605460773926252709673798854981728706958,2572472060214820866356471446756869207777634511162608141048933777142763179057336920579496579140841791231847807226195583375,571203542291081249072986258221022827847342842302904117613240035343843881765017429002283454516104915952016,69726994908579254037229767849245950664958843054553725294584965251934554376099215438017758751579283857,571203542291081249072986258221022827847342842302904117613240035343844546379015321460219906419634787688850,571203542291081249072986258221022827847342842302904132587055283717623836403879096634772960967779575505299,571203542291081249072986258221022827847342842302904117613240035343847869449004786167753679063555516768660,69726994908579254037229767849245950664958843054553727122443271938186341188181689927145118772871930261,45397310339271097166240286878232494481303454049517780234712023352464862838866497681297081260263656611791652364694,571203542291081249072986258221022827847342842302904117613240035349288399635752444417697448235012938899863,571203542291081249072986258221022827847342842302904132587055283717623836403879096634772960967781991424408,571203542291081249072986258221022827847342842302904132587055283717624501099006627507316094567097915515289,3046561925523937918860004803432289032526544040539337979353179464355597974220457560397830541317017491176037564278787645850,571203542291081249072986258221022827847342842302904129593899930463935324617860090105696671913852979487131,5376638963953921841557338118790298754611235307251757671237613231674188333053799830732960945316441048275326041941493260700,69726994908579254037229767849245950664958843054553726026317043940009395954048707922176891562288587165,571203542291081249072986258221022827847342842302904132587055283717633141730046052176055621829468545458590,571203542291081249072986258221022827847342842302904132587055283717624501017876989094037614473413822357919,571203542291081249072986258221022827847342842302904132587055283717622507175883311718900057160719295160736,14318200099804866259329524569989793177101509025,6277865078067270381115954804467916703304782805315185287591,8141586158628462313562397142892870903499510295450670440873,200727545010089185166370624409654501802,2700651025758472931435493548140735050981803,26286993318060046824709813300208044,169496123933992760279118803925729812910,5376638963953921841557338118790298754611235307251757671237613231674188333054022849076640692378556808447495418273301897660,25152079700957245532521807399821757,5376638963953921841557338118790298754611235307251757671245845173663033681343334007545493643861625332833455127037722337727,303083537579707492335030865584866992577,22124778550444591208909806031404287721620283863,8511596058176178471341524395659906089642530218787652556513847324848484557002467538898690519441915,8807608129782867031045693041567570441940358965759299676139466010269778786090787227222386858331954318832738815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8936986917675824793903811630003981972577211903180063449874273621202140227122110870064103503677877030872464772067793825249963128411639533562667509063885995031517791492926238479964292499975780827568312789386091802923256607531137993281181305067047406169164992937462051431699254602279196877422337584423705169914852683205249145119877614587030676858992179342230528553026453670932957590845777270446875628256735273507578701027390026934165089478924406034894607220672841840734137239404781172608490860023968625788103687647131307698705629627792495475040269028908246641983519438992542353044912104204062697954908535041194536637489078813783508025289389654712874456238329757092676389394687665279990213197180425432104844333614121730170275500926066081060842314262620060539590620661465492006883968577511739589649078801716025089806172894047376138072387566824887703191626597632477980780519512740091102137450979384324914057246825894304193697592268008900943619401706331383148148291902347395377067924691144491990455967954050434143467891599052503370265923778410335035539528808110509864879240648963249003543448463888103091885896096437017196215233692752427109524453424590920071458605447570384362519003786198208089367193165790188675792007391968565682093717254707980240015993161672465354451914405495213034720573393004826449240758019490394803885445354497786166600836433417628573612047772911250602329904117212106797063175405839846602589848149954933569497107335542045126425722794807684629140434193161333802806422084451578786660791937769491335138832775523788428409143268945029696749389623157806999183512006292503120097307847463273940016887953935785013493122994719380038080867788691362521064049929657111990663856792202963983519385054668357262546935850966588169523887678851974304577399799761279999719534863991495950316539530039664598356592369583034891077372145511053816485983404984817924074420614952017973975120028983775480039667085812742729832057893418272642250117911336564230405305198596557486479790149615754318879732713294048194942861890351459938837180098332542301118742110300029016434761571893183726364400382780152688640519346865829454356730786837893486945097253203595630182524648487427338947921987229288863139668003178831720385502180202026892234479018829094383900985160334801505599967270980119591945810657048242915083504219358340171799908852323353470141991926031472633382624277674274256018280425881035621013107445047750282365521151836737812878501841483343113787662148547242051620100949645286568511275792816703935608752236329957425600260850739598059611667900732929043924046303751877724918721921036353770143689186393948855302465279728850022293537276126515429276985177632353648260867301801485046971382076725466985160692779384813822499104449615893508530293789932359432050350688125090259784712975198646983369886282500963510871226778293376156453214479663042792695517729895731359917824105881022210804240859382549698988483115437606787232622401102357335659984369581163335883908936236320354604418645494016632520320562055087239447606732377912177941144079906113249351501370894887325357730056301079723908)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [314022468287942000287655205902938135715043275288404314092887546633116972568427907546884553646853202454535157118509593,8141586158628819130934744450660123121291832237798642000411,40242826342709977006577748664558114,69726994908579254037229767849245950664958843054553726757067862605460855045987603966197508571540857382,329669314667782341148691582941773865517,126832664879801548590384787256418259287514242809826918788460602236515067374158929341817402,4753998062509238268276360880701,21696115886713367581569410883856090192613504910596813965337154,980516218044207988565208048195,40242836246231619959596417774166596,69726994908579254037229767849245950664958843054553727122443271938186584577096933747064094352788792055,27259962848026280209685185745043724877885985650761226000635933802934453189168204980994,329668097495384046914276225284696351491,126832664879799737241021339259894262647903827020527152176819493749810806974489989544846084,44285042367278377380489996928092896929331738654323187798851601175240155909,895967623866030263477014334681407067165318324301276064921340517224283071994974402960898461166963628548870,895967623866030263477014334681407067286646312228244771328026765525278259497495959379683978996399596479239,74375036238680581607136417246394786328097403180588010491032714466592884269665364551344662323694510856,74375036238680581607136417246394786328097403180588010491032714466592884269665364551434754110135575305,203386568948766180408340216904882955018,74375036238680581607136417246394786328097403180588010491032714466592884269665364551344677719541654283,109371047835208773004195341988138511586754239880031059328034083274914936734370386931338708317986988812,3763492480380742175149576856333,7339766774710519918403701429710089409531009855566707660714449325579139904600430371283302823155923017556665102,7339766774710519918403701429710089409530942452406821129661694462102613792532076169878306711341109191685284623,7339766774710519918403701429710089409531009855566707709766279254700598128773459826242808489452596326823994128,4991224191936686690514219254435562206001348008799248236073287654734015904217854651108096004341837001180422929,4991224191936686690514219254435562206001348008799248236073287654600184194486337770101806244167031610799137554,4991224191936686690514219254435562206001348008799248236073287654734026796578613241751969696506270029243851539,609280296867271324525661530082466089599773926855376981942539996910328907937108569925667788712432705315604,4991224191936686690514219254435562206001348008799248236073287654689414413820793404831070525132244325167637269,5890275649404794723065662502462361982974625024553667598084086180642741068969744457855271938983320201807897366,3723869935315049426203943150359,30830500683885788242436133569864472,7339766774710519918403701369142495135964767004915880390496547794390113549682834588485783674029364790092210969,109371047835208772397096476401538948643388438025317979635261873624765289670607507603731400948598285082,895967623866030263477014334681407398624382623584817032427578917601889094951432655497757327116699229594395,4575714142751846661379519193884,265865964756390814444975775839269266205,329669233399475294901120409456166216478,84326752191330156751736330182230926473514668303712170841773015506260850232913460552701326401248275012600616559391,20690286338072728018798954493453088,74559916190845624174721319445971862082468158659797528431491195675690404488433012238636331659791358961596932137762,551688214137298088192498069133324158702632717569992949240984951425097562540603389089989828429761123116583435645330211,67344752702306895531310799454751432341773992088837729172457018531431480900960466670446838147791745839450158113572,4460688102808745235149595802857950492928090918,8511596058176057002671761253568552086204485356025139266975327299149151568006749747724674422711079,84326752191330156751736330182230926473514668303712170841773021492571556740291813514994401207143523523300312589096,45397310339271097166240286878232494481303454049517780234712056284481346046309988690023388086515665434558423212841,656327998529531474799479750828893890943754309967255575102247708944603067999715088437708041304292048931824851570762539,181247613138379316961433487673020405765277484491564,157130338433506683903088477199329891199830707315502,80118163882999447607358368021105211296846444185048016670206960855689702433546322226343861574380627215141717517103,656327998529531474799479750828893890943754309967255575103252584675663291179600752922543618272542751011581870464934704,195846616814313565977605274804110886379525919286066,270789598507603105943241760626702091456648456000733916995772647724025530463626395998572576564138694500073777622606749592061059892,68544546035089997627201164352378097208097294098236410491084738924772763050429332345135663975209615322696130143030,1039013190695334286055414109110077884411013894385199724933396076184202073482657543930473718583,121319087723320984968784310167092935301088325772088,7871687354483501998499691075807841635354505588774858236729,9101498476146009668870518047862338339833902436521588786863055823528692625820502066023089619395911399950623546,656327998529531474799479750828893890943754309967255575102247708944603067865921508940965133155480728738827399283712827,2648463604698016819374578202661668431648409930377264735037,3065359284055871379528296362861556567109854061060004356926,184143670566327641581416259129843484453882479484929331246925025288159458044989511935510206691497269988722607002442329609801409343,7339766774710519918403701429710089409531009855566707660711456170225886215423949224745899875531667667708650307,139213606577682076026877718164925830325994923631429,4679299418448537592405903427346619005725432564145390531487662369982789427907505996050757095059261631271904070,1113240908809296669176996273481075705912722680145022958031454825529173185725010154360875684016557902013263,26043505326505768456881824881746769,42269779647145509667787327188378450,609280296867271324525661530082466089599773926855376981942539996910328907937108569924929756797905626309461,48253138119924078371353908215486001328331443267069609763930490730130553508136550085670423359105067792617670026130,1307903929471619868932932772880383692260965505126565062093416385509844791124946814437228127185,8511596058176178471358714492828893380501201133391532089088436923035281762657233302878262447416283,6700075005177540809385629524096183877491472248576722666692892773753830,40989747311645852435928071244644771275057049484457775940472938648601820363072521969049289415719678848165738730569867913700351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4312739226697576945558334128667606178093837238462989326449551165348345848728487464725390567111854074323194337242832265824313842134742529682638955393982928839177781838577743652320996702809967380570270976171017725986282455240667881308531477462938740856390100293601192154921368467309024141347974173113318203428500816740880922588289546505271644228489731448466094858409962052622876204818213017279156418427010372207838626986949949014276603182562054349679317047368571650029811723630557280291084546803713682155473576012575671901076191361450347366258029659480836505509880351550821498454354618632669866523177101530152731176186280451726592616281974886283340849002485664756152088497898358798115389383034595714353583821228840029301192269469957671407458122149663666237372178181591552375364493042534046833127540658188625546135533577239877471353557307598400418052840357373697668525515512355136993566632551415911993078656107835756090525130121623358426300160503712938290175680641972678097290031264813734732194161432601013433503628772083873197972924055899394892731148857003699275488237746342281951952777060709195292538357175744496083140287677661804960731529022786077545723737222191835637881558268300116610852761162089391626159928024547426925196936238518513853998746728547638366917917459925913654094630419492155109820210150851253466971557686735645829511476458934647539823850565064301446043415218653677022141963990290973531811802917260105381318752230598120080629665184433372004202257844048594357189621826502970896131072608480261003044957964648673070696297458425305814057967543835433261774049273393598085664413956562498243800111605599316703087603973545974349388183532600102286225407728213997212989944767719047545975677425745495207719599472559593066493255134853632128804323000824595607486696014420749681103198109058336051831133917691431055707257897285394056805026063499478800869974660098658917597657864182063701356587092996061500994550437303882789246098800702172517468517530089391966515792184751368383027983073890171460480734057821560558493257916679358048148420839800744031355923712732439309591320030027434963457853115985607269797853332419965497464671336354843360380695134622255073313595728893990889476595824231761096545501163348277282989318110713906907958225234329503259276358405496789539079308835019821308511417441854490861693454451121198063358554075891988103383122349823265442934516049804410825139913276201503290681221297715006065084293217970318035931428203035395873090065919650407350169892889339045096143992007191215217249893490348067885672491317674390110504422923535536515252587031496413623427632809703867166165374344722594644814019078126689231641110457139897312711117078556652944427160150452424500633187174688211449037406019114653494766931989902644281522247166451522299403811671826011189998170361122609926372918600621991015705255072160353424195476600674643971749505356551523909657199299224809930383127501201521935836488008507546485190930800475807023061195487170335137195505012195352687924912192007047803423014088219807178241505090993560301777901694303329755194724085619032580424070708155581779855354482831810770447603157434895924)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1307903929471619868932932772880383692604250500629578882044799254497421576963440090059703952484,1307903929471619868932932772880383692260965505126386645241461386008781231045216231326344127898,1307903929471619868932932772880383692260965505126386645241461791855043710364285554255229724141,119468983399643389063987103544521718446428642230558639178558274913138869795431096597177019516059703527933933667536200032995011173517045966335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17077766774232445460371356381235015713281315874898486262329811387871818189943099142403229856026271945739361093680171733112513380142977947030350173559130413907403117741226345113168810288914734325351920954509723322277392091662923659427641443130876198066082437885082294101822431797396775811507322890412475320539304793821204830080463313079361100470471003666950447445755809904336526042052509774774419531056257360676763442108639840927839770789098578795417454252097446194690052227129862006360872030596637379421308848564429606803993111719989712636118219720301726203007593215967541663931384510878482564260624480985101392011943763358899338256367951954387098927309812340358781451359345599773417633148086528234032247710063180717120025612521027890114096753699180616849789846552885464988305326198138636963786841375488150654256060660471738033736929564010624720699612373696557950523587414052326922798861472287251764961077743676826068260455900220259951230635105499176694404262196255542115186376561077145305895603679265263380564044194219900971657122026942262480486736631420016147518100027245239363820460972066202772168707383357042768781246985952941230777385819394282877149564817027559850016538633326502037725149519077684169078931501305184088365826597346912669621115360270403167964384528365126430743868374026146936259504259118509603499559655189096765873824179652008151330273479038861652105563374578081612936693639284368847928164672073074490520970134034810443486089242053959405821833372453890145639611988257090829932172935764212675701900666633201965753708583434027239554863706686589214752071848861214317987968350606921923700419649181071656969519228923710065831142944068133059888980788977737584825102702087405585690638834371726696099057488346905117055064346705157681100323402589384079226036579436750289290305060144338554450297094725986587669246044528875370243383570351611069487140010108498298063214967253666053799597962943507549617365351633254069293424821210530778076635600373336730550893577503104964877624510760919758721486889957187511229367913371149550461097992723883896172087020259570616849421879882365523908380956563236802481059577658521625745376729510902775779864681470440621961892662997466250493959476896064801350879890009258967059045687523737735649993409998726881286724307289788028354715990248189099047048137506375873126748078014357518174928375829867706219021854460977771375133837902013428943023090036229471990023171243281663389161068110014398294960281801396361467155068857122394746876377953186083503915496909692635942798870898380140303720834925496192534012399986533382153053628949953658236739255180852552255956689524515481377351336320354700779769467538473199928954152586183861488399738984666861126366163085676858368167309684042919031825333053838812811160)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [29202631740252009253616727407315757152461362611856369727910361328123200306757871511140,111563271421111049583212188684210370759344204017981076248038911751204869014758934616004982209940039270,30830530399283614961624373072930407,351589567648702632738011704351084684904,19489287279123363926007338117749649251316358294552667915628684163978836048347370989161,26936109645076196025618161952007786,573444380992426457156742535124574392479203970823194711304122277584822570337727693853808744980065154082411,573444380992426457156742535126384085585303230972770403769258211874658870719102546571664800131739119887980,69726994908579254037311299052657280062723531124430369725067738091851315606491836304106702533732443757,60127387775379220591507731313565431516367783476695889708843765657457739642440530190100861372304145290643781035630,16554938541577748472847471869819943175801209152374427219135516545697128789795996221887940728563312,135618056532604915793123354304494629349535600446992734513998585028557119818789194296678555288611169905,70000534789114557758391422744698995544676463913534845985737344976471400935833803385943297494710593138,117573238053145067113493346183844598232002067160256963840808887218224689942301535316920404344760804979,70000534789114557758391422744919932322424710812090795670366175248224992043762663288445457708760540788,7339769015549221263611783607561092858422046538381839537571795659983732874413379455660466103657586118518482550,126832664879801548590533081777851642772586833679889954900942363553402307681086888107681399,8511596058176178471351476935111858312359241417866987861142366337574623298295603288680861498713720,1039013190695334286053647005924160657593031346621181861039429177955811411225760689164646459001,8511596058176178471351476935111856666854708616589599560394917513776552720506675554926953087739514,70000534789114557758391422744919932322424107768959493545927073765077621588053201252311371961008760443,8511596058176178471351476493400100345285970148001477304480383901008608398017129826004582856238716,8511596058176178471351476272530724109814426038414123826547618102261681553205463209032952683013757,8511596058176178471351476935111856666854708616589599560394917513776552720506675554926953087739518,8544987156874335663866140471684132619671454252075356700750689007837290423995824094866760745985664,8544987156874335663866140471711094211240217167477790558374383141499414905951273580695811264718465,70000534789114557758391422744257283783419184898564983270591628675032094754649526531111049066038011522,8511596058176178471351476272530724109814303432781620845656909275700809083999445895353166433724035,571203542291081249072986258221022827847342842302904117613240035349293716710034481036288530973994380273284,60127369418428579171563122113338556561799326502079943319490885770725661043614267534815231031032301741534722762373,42513168562388296929422340031817352,571203542291081249072986258221022827847342842302904132587055283717624501017876989092709286748529648313993,11374692334266168799627486669565117960050615946,11770924739927883088588951477190821762804332264911628510861,571203542291081249072986258221022827847347779218359698010878031266852146019738580583098714760970087016080,402582038136814802204468883,8511596058176178471351477155967736472340166149960207705550385831340448563226212556076605134448276,35535793401932841276278785468990718005763716685619073837549085025974890218218663052865933317491474692172321386237763229165205,106067228877151385419309299435674035805658289848732960367650455,135618056532604915489566496795785353548568818500177104169934575380500992823390697305924746360991622811,2384668572621533549006481909425776626864762239706178358258751320886780566743308509478706651922995711270475303734430393203635330852516,7339766774710519918403701429850898017797890676386357476142152185203917114874355915184855889571064548906084005,895967623866030263477014334681407398624390851509607856765108244757606767941440524612162644525818298082994,15482503037085149974412205475636994537182743026838266441244088613673318274390804244368,17201464199093058415306137727838105,7339766774710519918403701429895362180285929890191716359586465674265106369547487362370419670625313518616946587,1225137493077265734826561461115086572005280,9101173711790894859692167319244151907527006457970896103386039289247632180265234681588618395133496753154795427,53011559360856856585287904925659868458706212235686297595240380746885801930,135618056532604915489566503128165233714298255726715346832554536106203279225609043213761371793740900300,30505982130226771129706851936806865,1039013190695334286053647005910995616798184031299496543361753324962983241221758241201593624538,571203542291081249072986258221022827847347779218359698010878031266852146019817812374751711260276571613147,571203542291081249072986258221022827847342842302904117613240035398299030899429113559050933970710636373980,69726994908579254037229767849245950664959445705366174073593509676129412375741831735262336954652534749,4714342874379803979978128140254,571203542291081249072986258221022827847347779218359698010878031266852146182116712957071719782634404030431,571203542291081249072986258221022827847347779218359698010878031266852146019807908854437428218077378619360,8511596058176178471341524395659906087031108771307827794749141266916618380573051270354170076571617,1200572908802211636112826292152535379023866945360826704437170667828422225710584333404815819116271477303266,1191613929833500419270596523030261601911380363371888106297570711424567058225863689623292309143185048840163,69726994908579254037229767849245950664959445705366174073593509676129412375741831735172245170627389412,146827716497117851601975553519665994055418529157478192622874601096533388878967551422682841931013269477,144640465772334839677603051292548372690065359726584980186448830490123435879768175499459328753990215654,143546840409943333715416800178989562007388775011138373968235945186918459380168487537847572165478688743,145734091134726345639789302406107183372741944442031586404661715793328412379367863461071085342501742568,141359589685160321791044297951871940642035605580245161531810174580508506380969111614624058988455634921,145460684794128469149242739627717480702072798263169934850911479205635323366164180349652598607419910122,69726994908579254037229767849245950664959445705366174073593509676129412316311038443007166726096922603,571203542291081249072986258221022827847342842302904126601110933879600832147826190619943548059151142856684,4679299418448537592405903427346619005725432564145390899373404645819360984263868469779160444611441757549340653,571203542291081249072986258221022827847347779218359698010878031266852145938688182423068722911841441916910,69726994908579254037229767849245950664958843054553725294584965258581424601002526546502412092057954287,1193853674575678223481153965310830046189502008869122755826988775778946354779758341899054250615650916607984,1039013190695334286052432177204578379764539644935037572601213533559156308086402719434271729649,1039013190695334286052432177204578379764539644935037572601213533559144217942528670423842924530,1191613929833500419270596523030261601911380363371888106299397588460340984733248789100765877609358193436659,69726994908579254037229767849245950664959445705366174073593509676129412316307409009091055643353262068,69726994908579254037229767849245950664959445705366174073593509676129412355921490266223224440125237237,314022468287942000287655205902938135715043275288404314092887423967622457890395285921665363109665305858945776997214198,69726994908579254037229767849245950664959445705366174073593509676129412375741832178218381904305039351,1184894695606967006638924196188556269077015426880184157687388819375091187295037698117530740642564488144888,38332820835930419956989160876823502894902743565479039435353639065992651470436607328203636316116388656030087751673,69726994908579254037229767849245950664959445705366174073593509676129412346031271087795302717049645050,8511596058176178471341524395659906087031108771307827794749141266916539148781840995712632621213691,8511596058176178471341524395659906087031108771307827794749141266916608477052736987311970883577852,38332820835930419956989160876823502894902743565479039234265704175733956024631105479245449933319195532840640030717,660021936610443457225630910838282354737980535523861710730783315969025816509878052044359898096649165106014202093479934,8511596058176178471341524395659906087031108771307827794749141266916588670012108421227572497590271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10274706220675521423529052409822842256934815981375405199795774501480077874412336447697095460016191455706606284879212600679753265764815871081022850236750764824318921604614477401985006211076320832118056573474382393331046909654459170003484316394859842835348498254102845218588496403810265758960546341857462639274406528012259173888571375924695485898400392880468890230106308572401890651591923745478599142604002376036816831306831914075162242272902354402155366349907034660739329930629044132365692708610823670339683124312165907943172041965542551297534948630401829241706045122238339610551179763946538989077236374803258925894115986792484343491691961160402956874511092386393116452499145621224794646834949042236092643683337553003425458770206776573537918836940925278932807229400522795197101472964175337821319527713229816887436128048068029422876087813412435949000506585688736624122672698190873574060845678711116053175475856794415061897820911886812886949703643954496478301335663538888544048819204050851458681246469492539491757125093152113011131625073783123511870714789511597107061572423259294792738592161917073705343379095646722066516152562381204502768405280027922626118447910245959028738429633383119918125390884966309341020734202950981329112715208902200078896542244328685986982775594132952180093126753414640017078663107820089109083071895665182265858407126028465559070674160259134519208709763796217568329816150836402413427662889662911752177771359879034281145759730488844980646185692870559030510820977093786628992275445840240178347915934079947535440974725380011395410546880955969059637825951372880037479587309024851302050158759243472280112155397754677462199344121608524230211918447836873245600957194890786387084920339014467569773365242210162944282079988908103848779281961393305369080241517141568735457539171946120594707050852460507197938913446258932147175645524249730861602528157194944018912137640922236086495211779090162449192196462770990966341578952323898141412737589397904951775272306001978771486941873544269510343814143311850402761771115581855299817193582171486234524918131324351230996573619283017741021935675511707767715832702603495752850002236386270523706221573158588990813386589379389089034689462663150367223597302622900804051658266795823226448500901789735103568582642498311248714360718570535437698786527463281038821816398730232749719865093568189834631711719030594093802940756792765727940643682434702770010822546997524287375963658295468147475583169426746778987197198673021892388058816285746586159528831494233132463834778516277098675714240681986654692059639087356555612056894088424867655463220480506911149747812653328511670247162622753366854561704410402437557626590037318808404845842883109663774527294599423457635095478843438154004876610345364626328322262823477626373310383974387772699858503895635770904954193880447982329555874353983652830335026711743608367630849737570878254482829616095820098309749843564765438351738856174732456680788962550899952141609283870486607328913061908947023502953402265876102109166394650135862917655947696795472510462766869091982210852480996493283185967672416717769156320455104913943619631697229491196334477816354048027883669649908023864997592337745900)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820835930419956989160876823502894902743565479039837112735910639124618895295721951867254379038007326069073920,1193853674575678223481153965310830046189502008869122755826988775778946354779758341900087286298177160980481,314022468287942000287655205902938135715045989386378668253714879673214767925810831178399698082052840837855511455049730,42724575324255069250147297574293976322599746508648894061300954657502151844843704801914873936486569621553514328372686362880003,1039013190695334286052432177204578379764539644935037572601213533559164770271920059065103919108,80118163882999447607358368021105211296845008540924752820098597283276295624387644866607862566779216314092291729413,69726994908579254037229767849245950664959445705366174073593509676129412346030062309549640677551351815,17756431249283260394194670364711606531014745881734611187773733420480536299628036739401051185195016,141359589685160321791044297951871940642035605580245161531944104293557891493070973698043527981804136457,4679299418448537592405903427346619005725432564145390531487662369090683384751659416161634087419583141985232906,1356792792903647535003375213267902273519526551212389402002356210843914558441161231355814717453,16054316580033785157449373481793453915246513661880119310346870246035319704209325730777217674782740,4697656369089957585917894869169273714831228445381697776096360205616375895880599774370136131023449766878095381,3349169333112247519210307831397308962657052243350687647491666248122449141259215832103530327162454033997215235455144011948,571203542291081249072986258221022827847342842302904132587055283717624501099006627507315968444318116587855,24345959509687686603305992884808446517922375392183016718758215188326096761360392235356,571203542291081249072986258221022827847342842302904132587055283717624501017876989092709412871309447244125,571203542291081249072986258221022827847342842302904132587055283717630483274103999945881229426344486611296,106067228877151385419309278831504256482633162117932760737065313,330042799737249488999393635,611520041609449128736218972363941147304984737019969157429559107217313422152040066611063435955393316104557,9112358713290827404502316897556700317231926017822532009377955889217915828051709142515703502449017,9112358713290827404502316897556723354698002482161917500373714355584447612344147723351274670893505,173312929573668208536188163845092774547340506482096885487788406349305294265131734029531669071303640682217576280414395175656335812,5009572180864607262607105821612816572433623225213165901114674404651517623579696236223461376997090746332981730,41038415305642862695277410890652193361376241460957773593832661165200317156642773994302461580481950903303109978623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 50073406528358613466611618636167682525974301170789854042963325599220370381818750905102319115151131650329053382253633580331071742615164837551222706452549378921844548279739894578724858820015450358031514102095526543102089326361283782332330531424478420300982879220984563167482500579183114218093591454726278074978543199835083974566505005378606520029580307762243182550978086218984716013857259073318054051699780256141973913741734019252084490547530394919643273764252406390808640035738509276249434792967862920109440306784850279900486444019569362214035460833973122156021455895944218820380015689847740952764360637927752584352687851631916213837372417927664065283438168842308695365195913155591700216058505275344112208224634343025338216035263594979171558968352062849501719777224047985022443733589504995631719406963681184218781322515456700433368530215776965947560796352037051794718174172495008513946388541127977231897363677729264667016723184650655892698261388074635171205163502198036974924687609235014897406842257238820810110966072421317174854345504956502429514094569122873488388501129113014959885151579774454675137419228477122512476340813995638273698109525022152130727177725632923695155219248700225674449854125958060357429239684972128853793821994138643661519362317052137708935712411638256888516359618507041660682561894389992190411438108192017929308118088741393707517002647312140650568693724212411485346416359624325963651655474905838571389171999501268989355101447728067940678767484699381054932243110734550414599095207731370217748091770809583303220561996658335257926298399163138070006401946787791422377405497123973253708300478627223970569322590407866113631681663921852466644553733221381348377547692958371163038298843825601738505856699906273259780402495390008688147452847475218579746014891103648119982988204973540817790795881525681167434181577638908303576842036785758845243358691153295958507246292911663770879877484478439023972394428789109610418423176472358712572888278970219339424446996640598369945905016302470415312475422251683780561593142610098541550440501158248480721067868901890141266856608182126954862585577715455018056045690730569103058051504267792191607071828736215216314621020615085900139880570372134015619875615773583305713090298621364707425295044965505272216529841895118287618770751066520390177943234412168615657517988885360674304058815038502878101091720163590176644647800210253896133996362974526538720925912269572615536670915636436550450708461958195855101558894083524805617531353959206456856622840388889000144812094335693003406599247666502451768690440198147026009980875766193510366019726850693514752260241822594532039816047473690203392977921018951638761746885437769764019125371646084785120829450454641597366097166717813696261057243883242733905314621783985518110713102287924415376021109537257486322839031821332673343358952794036152917299240499430731524318562812913063876922248492286458673559108160217003077462810557014894474)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [135784726042908838458393765949557726341961711910702765127687909780442969051475458226498421,135784726042908838458393765949557726341961711910702765127687909780442969051460064526838712,69726994908579254037229767849245950664958843054553727122443271938187314823075665490939629400980827065,9112358713290827404502316897556700317231926017822532009377950571900215171672984137497729573170116,1039013190695334286053647113765592831096196721719066064612937755791485565712096306823124069317,69726994908579254037229767849245950664958843054553727122443271938186503467270397538424418316039859143,135784726042908838458393765949557726341961711910702765127687909780442969303681435405757424,611520041609449128736218972370273527185150466457122129899217725834222667218159602858878965376310011079679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 844995889087424869214292091504904450276730987298957179709987164702109463879611458809938053858387178168593935587567240412538830989100050709606691830932795052168942260609230833569241435661951498032453103191013374493121424406072006896221375798155875030720249009966650029839231037328788023354223669626838900929096298918963280055898233728714513025197076158226258984476697158863153506083028394602118260050648113897051538861520772860017719666050427584923686119613908848584951571087708384755999744659942018293491353631303794723734951162606823528351107934141298604265386982500855051221566559056866712513652288348259711361244578962448753431604344453373731128849523847634431997779702149029223071600538904642505216926185766317086950570568100913184390025617864304144786342172916084307269667297478892747095326892640721899753573835750679355320967051533574406289552535719533692115707782467907469037179338191938315476406854761983227659067899481390367402389799989540878650503528592844051106561186342572966148305415087307335911239472894074514832570304660419816741714355709488390275208407042403016843141014602827587397573294946620994350393508809161657968216062826276519313179404408457358827158491212162718782045769257125506525247234424896992884852039730502529405938810774678053391965089873825237243895388292653269214734646543962978926369616549440376936297380058374108813240646235485969304948449560202291294728907132522964429854249865097107428286499428637240458021563993028701404745254746892223063842381592641127998318708539473276222581117916391416900474080604493002008345332755723948198008449334690298885054146776410822254400967176094040015956329486532845412357986030263373117454204685187557612254534001344445734699523496457126483883830163515072852921151302652236999383358779480051768690143754498489468066505867002220716574634560795908572539434785458976619289694728601936562667733442397770819131522110156047887085763269407146251313702732623016070159959607206186926313363626751114239921904529262633692543959719846837049276089242622199129429782224897466455152428110823459454121720871116747903872111908681799954950979230889826271401721139629609478883465199146382000963120663934099719172279094774414854109963709418410311536072335087224813877895047691577527913656965645801305383092999913133004318411893625466077639424623651678274435731197423289911055688187019847698567061171553780323615568431905230156673085989759388468402448615596540459342076223103262449210070913040888255262533757245725712879227693364439954103984770186128946176360376147007479157671510971476127063978071326982684009388478073210489127838650101232224242065355948610320048402733992953581606195207383783147222552899371515514700781140719390843873537856249333958236875767742964801473485793513041450159764068101777198932833071487727422194871596912455234810219958910476686598108349048625151760962)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1039013190695334286054530577737902023986948062469960154400297508195640009002015831579185753104,150114232941360360034730171877063514520137821998052288026102890055647165527679154220173981496676625432,2384668572621533549006481909425776900337925774205629777640009374546461217556371824964192167624264865236347828802961748922816813706273,45191248932497076101248420163988518,571203542291081249074564743411198982001890228208064754165039540986701117278985459243453203520820581870665,69726994908579254037422454029355916660125407416250961344876838766323522910024808547463858320782240842,571203542291081249074564743411198982001890228208113805994968662444925290308440418749119500194129849199691,571203542291081249072986258221022828022592369068510820294340228071725849311708747735632774203507237563468,571203542291081249072986258221022828022592369068510820294340094240016117794827741445872599398116856278093,571203542291081249072986258221022828022592369068510820294340228082618210070299391609324938636535300992078,69726994908579254037422454029356037988113334384957368031125139761511025431581227332981687756750171215,4697656369089957537028035758403615550310224642901018737116786233188599506554037430167013654066493026245651537,571203542291081249074564743411198981934487068924135453039328309850498143612863989515365516115963403152466,69726994908579254037229767849245950686351607552308449742961448177518976104792782069110542555569826899,8511596058176178471341524395659906089642530218787652556513848654482296886583161745214304910683220,573444380992426457156742594414647873038573043339941611511373945579670930228069836406733705183921543687253,8511596058176178471341524395659906089642530218787652556513848654482296886583161835306091351747670,21073691117279812537250456479073542933897858564329576780501179628918373233268748575075968031313826500417177157182030637804631,8511596058176178471341524395659906089642530218787652556513848654482296886583161745229700757826648,8511596058176785570230632257443319095768335370437506745552954417286774401590770163049466834299993,571203542291081249074504175816925415759039577380794536263508351960346199683202661724304076962593117416538,8511596058176178471365045657880375729966480657357813973343304267639710638711442555742097445596251,69726994908579254037422454029687375732652615748069744241802093790808380810268294893713358140202921052,571203542291081249074564743411198982001890228208187353809039830533867985622272769186696150493410583751773,69726994908579254037229767849245950686351607552308449742961448177518976104792781331078628028490820702,571203542291081249074564743411198982001890228208064751171884187733011940797838921840505579265470733855839,571203542291081249074564884219807248882711047857880181867899165763911391204529360796519618662351931288672,69726994908579254037422454029687375732652615748042805112604372090019469376146459811647217175451774050,2572472060214875914814502333751278478073972707210188253150139385838465324896041763209552384683402686466713711250952531043,571203542291121990789770141484957130331569784893907234233015289438323401298000920640350603610110266813541,8544987156874335663866140471765014104574763646353663130765759738371033244265733723917567861566586,2991152096371856379651057462422,126832664879801548590708321429580742522283060393289882135901606225972634302226516435643548,78915710080619244994678953955549070738828659075883693046419129800366438023763182148674942284014481521429029432479,38332820835933700900001132769702259323624658190184825034492923043182448348369099504503490559776335363959148358816,34401353679209041055179220847963298,8511596058176178471363236406486019626947229646469240277380363600300597763573245438465736901242046,69726994908579254037229768755859458658651704948354728295322805333058519549096399558552043685532511630,72151925799181246718293717360019522167596604573625713842659069443124623287920885748521310213310888264768414395797,522114914923062783263931058961990101637293535929776112877156919661103466643222129697772148467942708582945289828150679,211377857977196408066011867667874837322226550024136421516506942721638373306380301407202723,571203542291081249074564824934257890714555302346059045737225902732241669453016547386010288270370985323941,8544987156874335745390107429764595864541344562284217243310652725340635677654803741813347167874470,70000534789114558304818954300523502389856928520893683232012891659288473575159045382684409708159282599,70000534789114558426265402839476322268351731869525839001573756216121597637791422132871953294672637352,69726994908584725260993290747981784207248615989449715144890431587511610182507956628489322402106420649,70000534789114558426265407362825893143659584424403607760666261215819535042212998888815118759627959722,70000534789114558304818954300523408030042990450523099773020985607433745389444104454546640097771629995,8511596058176724898883032759618698555506732310885266388232254169977600779015839531988043421560236,8544987156874335730564196657803724784211391267652609263086883967124963274330011906895160371424685,8544987156874335730567815381690913532621118101988709157741602237176768064939938286039495998549422,949721497678297564530392897540193972553728055579818822011628499175930194577179559841274171544740965756335,8544987156874335730564196657817204757947142463319693425289131668289592230688042952998610823916976,8544987156874335730568720007388080065799697341088452517794131366226996652264798896164075779239345,1039013190695334286053647005914287630249104110368252045944085074925914996031959209984554806706,8511596058176482028216223202104697639095731613563455600807431140033868427887056820738313181834675,1039013190695400984109833125516326403616309528122622400200683206540080669485840889059775458740,126832664879806071940306197823522627734499023044219911024237316451860034131580062959513013,8544987156874335730568720007388080065397521465318701863135393480399186268118038136301177131871670,8544987156874335745385584080099317958427368714371048091930695540838826151841419354578110822591927,8544987156874335745387393552673053481284710886460000614399952930868359628177392514302252949810616,70000534789114558001239884610568630176948938244911729204304402324995156085595465329043818091269696953,1039013190695371341334988386050271102152211668977935063849162596728933464339246881001288347066,8544987156874335730564196657722844944210282633258995886712137503636833954790848601565230228680123,70000534789114558426265402839476227908538396842286557667020951647414239907785943240868269432036765116,1039013190695400984109832788505473929288932350365409926694250962085186774633115730473455300029,1039013190695400984109833138996299536324373893082345500965237000713327565480752906762476170686,1039013190695371341334988035559445495116770126260999489578176558100792673491609704712267476415,8544987156874335700921421813050778756179394981198255507308505778548789264375631160732297830968768,70000534789114558426265402839476227926640152176353018373432269127114351334547929415082985023497940417,8544987156874335693510728101876053488397087152180980347756421995742723687249990728043756693597634,8511596058176299903007578696679553181750028745168618007974117303882575382787630731502878145490371,1039013190695334286054530429446676822757180749506292391514427349656466533969432126465889119684,8544987156874335700921421813050810022172054872839672942822191199006901213564005818309645185428933,8511596058176178471365046872709062401751011336175774156758508786193275247735973903554818311564742,8511596058176178471358714492828896672313784797933111536797783083906873029390066066929385562287559,571203542291101620430006685470926446236580951156604395286774560322207946126963166784776392518028906048968,307606752967838851392222751110707227223207239208145309048299664247573731978699,763342680589802414376750352186345261828199385090403803,8511596058176178471369571547428727785257167364119668894538983335637356968479510351973718566219263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 375425861525718301148859273163407115619989088716271802130556929595393404892811520084722800861691515955025424250053546662748741986498629296009847517468643866494567225197067017258570634346634059513690380405498043792469003832208929721938989034929673223556806493470418327445524560387409503335290933483298910349308180857323502269335779580661329925114848832554127478450999809335712174786383871791539149142943783485679769985450981552189817863391548940437490511647404624721216501701115291739387864015606702148211456071102289489781218759346579259344157930997882045544199757154385935035831691553537753416560219611400601992629776908535156384243563158368402859627900493882484509721646235487978486813455991761623901948412582370647262180995272995549558150660902789041691881434630751114420416965804559588831626841242424351935457888098298192834420735449091771564364828436618758911710263953180570358696660280990673369113207164523678833635588203951659999648317611704106725256461045643493142234908564550900741318104557965698513464601683005597903370575838048967305294754847504502453643318681208594552831060711892262020157415242193927452633344108745352916329505244872423918346115074097722104315831427858846852279906084881155649053503014962563359245682880052040060128262761390844834432123492272427146654087526165111891970692555923145431454550121890378943542768994323624452437344203940400498272795198757662842539191828536890029534497315989107275920332744029091628436668470070311063251189780326799517936571121498443626811834109515532000018113827664340065466303359007268502942425598162597742284418513557043195186942230550152133493828321954233670892686102476694771546651586138470850905909102879288282445160907526446817950389178103660960312565796593751076680234433857461944444160136740742945955588164711778143710052810108573867653349190623391673665314092941636184947980009397852590006444656680220165500757551179749443742338306957561906430670552220888786940611061743820158138261895653893158038095382476594923325690080714063515315900031595718526515340239617779025535660116201389659876926278425926099288344286271551695382651155514571322683277758359751206050725193718999928572965356404554436121841269985393256140848430668763648886901076100241007478519813701730308824411691816967820697707192118518171131802737778402149137014655776387684567702910759697908588995755542019154477215870392476063627560191390485421852419691379605407089407573103618056148649019158304803782384642729938597632824523671394622894891720055862738209453747087257096809152642899900245534297475922949418148334806461430467900801075891953853722343555076524551162356975479607602929911858435776145921445653043790629283843305961740850792715818361858762109165737907076754511227628447991246500608738480148643515988403807896726821855258073486982042653066379812016515077890211858619551898296236852081135726280466146141392105451802566035922711707899260111407920020077999309396653395049738224879668676004891972449318981729434042253272227127186007092578160588316357850058411757968323359921663250866297084215827963100684426213647100505073722437775645997433342228575995155254014531833752070245486119797804090588403912157830549633187249434068)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [30830530399284352993549892046990856,17264260927333237504369424809036996538768040894044789752896019343162559491165396234575860349705416926136205295337452130668554347364855423,38944762012251852897356971795590814,8511596058176178471341524395659906087031108771307827884071904777833168312317721313624530465435351,2972662055309210572896626379592126218529958335279586369578106157072848547542366432144039413704404379492247695810053370783461831454430,15482503037085149974441826365915440747424201580569924712387778916398447800618770870074,4697656369089957537028034726279236259035829193059269166407072810466315888821208798738117731280567089148047166,571203542291081249074564884219807580220455587139243273294579997807445533298738734500700475829684329885509,131243588474137589798013999768412389573031778696613593856218485208603194589593775381404051238012694342,69726994908579254037370579173709058068874931229494361362121616620416929698802509222393740839117500236,17623245799386858102578680626094263194418146392073596855116905790084909683651542279442999336349521,314022468287942000288289363733309086014485317331827131924896866438141898737996345738725351667111920024115743792672605,314022468287942000287655234430892160235574049799781345386097469327671145409411190741774169114414671803799663141826435,4679299418448537592405903852446260455780834701654037019403241116952699026915941293318931145006397885734039462,571203542291081249073654117371586674221159699449789121503614984898476898193448928794864909235143510699952,4679299418448737849360051517287322007791774248480167230229246761570830496198958768732570509095316335016128456,324943386143256339526832739857705783337889075143536799930320475203247016763645803502514568323689380838385998102049710547836973047,38483200975584932543863840194718653010391751590574558620819364005996017929737244868238628176979382559708501094394,8544987156874335745385584080099317958427025429380660423044383112306044038112960942464730134589438,172635677632756224304678617840289976730537016651317942576026174902054311099501702952153731353657569886022905839300213532436574207]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1063870029768545320657283114942974733198233515949950730299068657066164588190599616674322852984416430958924532055695984625673642171946338028173754376516250263349560089598215481040054434661785478145747455746903457283551933397197826251924831804224390676684221316543298491809742483281682575939281263137671800968153436896577078880268385225609497869934194942602791234214348961847191604747353438107799752811188116907336404571639684710731788620716515602790570664338538168977793488629886102546863074194495712672269355529090213190505507127877299562007373795436768970319709297229802555218804883904609312419410742895230438270057720707768241578029147441579834648712105518889153190470341538569287617948225320774124108382138207756617424160384517781800836453760972179729713572928871253698658403382372575514620634166159680881162423181806634230045742958077624881478122917508001055734826925370642029026389421244683552660853133465924861314080841377870772543498813962000377858206735435288157962502772381621110042710594897033207421282697387277717497092446539324250824377777616040929654746884310233977056839477779283059314804667975379017024292300886518060701950534400170453725155241654696066397841200045180402656675993154645795887741815292056068666861527156990716419614039441072737235613631519427931991118874720582958317608494294312075801250297176062869710955328868517717794303790498784926446974485411179876481917147981846573295638215443444170225027320990489805824855188055491836932779107158148682427480125674250846304631233924583135516770084568163620525238951369722721338071553047600747905016657127077193524949251517892490307146381697024541428971035066210204235219564609995261582138174591489197833139664400089637854706572777708609674038957976417152450783066921650556277818857286334435081492830145003888347963890331361374924644203844853418195078266477185032048279284252832709304844522012561156710332547624321713400223667410408118178297668902779839068020290789529750682222752995069133526396245668065490778251635480838271049463044704577081475809290680580065155612293097271324553504310920669590469876865077697328051734572637050662224205782301030674932479185180402113003229057353511182589493353358548780200649404296128245581491361175975567491049073927439144182340536783481467513491216560155708905257023450500184763316825373308860892980484639142017637695040458164447894727529566205141998205018799218872395530280327351466844891288726490586090073000977772844950529160451443421997734358967715093930212181635089249562981633849598820957455372148826010195514842832515164685643087752993754249779768196921747245984877222599540862041186738341939565199237692188290228773782724703118819910457197610556580330530483248989983122225665058274361598984906419496867243843066761272561679362434485325859089677752803450902358164544973294011246461944597434841495275049926573654695380816486848483800369375163556607721611433326501501380758487433517)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [571203542291081249072986258221022827847342842302904132587055283717624501099006627507315968464109325889561,8511596058176724898883032759524356843927039138064638246745165162731297535523121743019772246864046,126832664879801548590384798778565820202334971902307281453116940617862521305126407820652791,571203542291073096454628949906763192807882809318542584514918418459113191321852171979294681938892572864762,1039013190695334286054530429456549850101107985759222206609771452686362949163233605645980774651,154208865999145605657357600560555241725,571203542324513089487381084365429687543117009496162543600784400077695060526245408080363409158884566675717,1039013190695334286052432177212806304825155036308421067251259820417331552633580310177370976523,141579090510109617855786768543780974860,1039013190695356519947565820857629813154577204835755408504868378367579598458295604073756799245,571203542291081249072986265648001458327265604868718245181120235894375136324996863251733694708109088502032,9835093268907717723036272985313569824963518016395892362749300649259589102184281578571706022698446235692544273,25680894312502955258130,8511596058176178471341524506330500324542444451703458043862647135383120062145556586726312487530771,751328036544107941889818901627442394320472415477772564,15578613991257154754108946268565781,314022468287953199559614035024900906550865528179158953413088596185763168150128649430679726779275688038042150488879407,169494825691395308244139977623165415729,4842032543881241547605136903820782084887007892308788067103198814212321303230387158389941539504963356731036131894688330067,1039013190695334286052432177204578380107836605751956340448802805955959352147417680772302221762,571203542291081249072986258226450803182815815793707541929259877149078841403163165623695137103392159150531,1039013190695400984109832936796699130518699658213554339089212271893734526131638708951970853317,126832664879801548590533081776244263363617724795224254536522954877658225720932204374241734,126832664879801548590384790551043033596304761127461368666851411418165328031455146756125129,21807546398118080190927161862437348372943385867789824765024328208439835287158542429875132584295651020590080325496247776795875757254619605,32897389179745941482635850369123304143551206957186335806978520264254533344441087655896950761827427409637963717300976944256301515911465720743110805429978817176297341790986547711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 54202759656615086093922726509826299828340234070968802279831365614088589668231299072415898487679346343217642570695863636313098197771150525231711166132077702218912755361978736834882511102950371391752598884273962012313344067908758513607401302505639689003637747492463899876713788486537569513185329413152581380139613648326011058795436061050118654036062468686065557555245194313781652832760857841201525334956661121429396387033195628554204380477348265086008955893075761258670525804737872162992036588394207774955557309727545165894182304815778786812659324170252966933140322394364389914420114834215424895649868834925724066046911489814717179225551753229748089468766513619986937399381658189876036003365895153489582737512038678608245182534445281109930945442200859407204749576371243947757216030603707374503987679527957996795870918826620668588201503484075337141631187871605753159467093048654768907377565440802155352231724895387491872810830566379827314232689134776883316446638742999846669392805466199366275147665322642835459747270242926731685572623204867327666361538469576632936051009450270378426039330188325877941032757248957399963699501188618700182888384586605961382692004867688595792579261262289745939584130592567395187482526800709566382554047244235211844371589382203148816759643339440628471429714957581273393412162239450260280017711263417587319317978671664191074759672685193330674000328191627082357022922495042608522089654782090597780342480609403866072646159016034746281501163768267954852304035892399950609823756237315570280701247253959824332069702631275485301646269340352697248297372850966736509846791211895137142846655518605653723770148120810260897115976374273384401764493687283684674818768063382800494442806998240345194401119041859421924296832863451206846103664596571619414643221917959664380932079693533804959341141479732653823578905557385596540939878766945775446582023705662098261515564284430477061149610980452487082929072242334167145412091736680939733136767153622407293336306709903702154534394762314825405355097142405764449904794491585096361277895686699989150852977686138922236876299646930242793547577672965163007647230738874731266964926455986519244958115223120271124842903140486178616149815152801550993576720399100478032555626840906568008813304873403652366819140226743081236116886031536516733339698364125060106423188256432404374945779221011591454945479177973999229855641036441844452851718332383316418070946006574083069006373269683123257639853130330828893424876856835093133147570013586178797386052269388908743080040131192040605750818001883164119871801279343556214577660398983738603783024287445884042052596141993965490335121753794497082257908999767772920978534003767031845792897197357363217717010306456019110682895547888077199735722326757361389373872740540436996599513654736908580407148631716104633264517646770013765390277529670095212021638439271959895892222157020549633149760985193712536598081286328670123794705992896848692194553541143716692)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4842280050209790579834694424229070318138567314769430255630915775807568036511934064325327711869546891380298076950104224400,69726994908579254037370579173598630150364752327419214033120367282441196791318999782114397579548668642,13630809339459857418953168171152099,38332820835930419957086952530377460241451147856140974160710514024353291517991947341350002773002079420519926575913,15482503037085149974412205475636994537182743026838266441244088611459708985545658053591,285804709538512620672153285104282055641,69726994908579254037229767849245950664958843054553727122443271938186584577096933747064103148076512218,18824324462786328761422470980056027,8511596058176178471358713278040656502548209363631320495889838240765784067942808112157773506130908,5651751793341827285858135672334454384412602581676754659740366671322899888452145418145968593512914784117437405,689911107585672276105729452189264451222241526083588215300337683831480780728282634126902059745157484491742,5651751793341827285858135672334454384412602581676754659740366671322899888452064288519644573355083573695198175,69726994908579254037229768755859553018465039656816977466811063787909995007908143978259803577371440098,126832664879801548590735312644852489476585267629360587675957923648028473598984896518730724,314022468287948720070129679412997861093014246706568934384424581601077459390171475072107046972868014305862339063296997,362873786048487618761795212352554470035395304599558883005139911752056707463667777361332936243213344081530931692039818002854687719,8511596058176482028216223202212548944296112815551915765049078737621079415522261232041984813806569,69726994908579254037370579173377720342438409782000225707314858358453302864322588926460493960801530858,1580432800146198529830725433074623290863464470886560747,15447031062972220021855568023283670988888636736385691644667150209651469962868716872491980592472159381494065173452218742127008965030163436,2582563900555196531656207461366743194061969897099687237892766070475963167188092948556670400871508650374090863015425586164,4697656369089957537028035758403608312531651719798261619737530533619331826505471622748677893789289818609529845,8511596058176178471351476272422862928774265056663505730687552057562893727505016039174149228311551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1073576313467251898826276921880680245728934682065588270986037865669798929308702609874431060066959795994893681908510632684389754673546771887282612578581413290833227521177128390454420526180166235598705626428410082462257455680626297887743146242051374742982691416205155436869146793446048335369624881305350017121015435504389083608252236232212933221910603154147617086630680248580226819399052816726508900372091529617061108700834917015586303024450639663135303774856558647030728873540311287996327127969195452033364967507225564309469695370241056330143215515413650767911209505652649983241507518261023430541309551630031327078345123064812821075227652405455716725036100160759210066469748525312775213531067867095008324582129060435636249662900942592226465699749854750562694255336980924224580017343173612743240090285852359221314843376075143366186187943987366147088096611977074153170322880740722788550424608675097210575287513539591887683198604941993736580733340130183004895179771220286248262214560948988236676880370697122892168944744012671885786473957740223212270440490330223969435924496867048767920145455663595535215574109867845645048847843772952270472930358489173302032110858893828163801149460591391190203537407960896501800578755708819893560289468024910402835181511739867339265572316942835618734747073130068859715877487896476491258354820265604944644231949220320134435686799246393431208894114657862284640498933852541132345628479868346359436180554204187622437603350556122950303867344088209963885369413375662690495597832756831237192156878748162081506602622763684206855866373256160383778327322852639139325314341683752173932259760134449248908788682432441832837489750277789667661737525997980243868927840027888263160642666644684466795430088028167486484602780532454906081239192970390094406436544451308672955500005514832172302797167205441923268402295828375687390748010522370192705366114941878588618660311244356309523737317938824663058995033163094322445296759208467943660935950465634178873836373853768170787267351380342605468748830103155315647815052432111505559800667807644679944491105414941737629835685616622460091051866032207089880202880076614503543523268027386443076650396719399133161290817072462869686993493501567383948794882839771026629520418638004626114333640516241780768006243847350143289842067904166041123776222802674811490967740884950287316639285147358337424877446201697431288935191052531040161106336150154314453403452125578867259802806520698213503604317638081895880783877851169501292258239964141255698083809682579400332684596042854668883322613048400414961377008879120485550682182868090944626183154001915304128046432671048867122089849373266596224226913078224884251270900871529238014364824895276044151523880673504693596284334191224492905886164689313518373018448809042510251492875460811734079268737893822230387242891880616043180902930777862779765372502005516196)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766329989535098798925017087256816163280012652374832131,126832664879801548590384787257422644631971817619767315151609016509611848915444604250207721,8511596058176178471358713278000210001533639475545347576337731634426308843074106505202368117847542,1039013190695334286052432177225970341283682778278373599182439867286625123421493532213261743607,8511596058176178471358714492828893380501201133391532089088436923035281762657233302878262447420927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1372303330306430298188731757102703448033093787211268622749461655874614594034084835634589074232566435067900421461901500431356871073749580982794361043483038181639510723080192736805619090559421673187189778531921459340576624091100765351982721902190812471419366419623760768220334308715397876196074538313993134109076684780117561467878353444604060490786211440316270470888775065499875247453260463194872441072070645809108544751567041748122881932902195379622944380996307144143805346707142410633461811868262475659595549938319388527830698284130452742460308948803554031211173007204019495730485333879988792905176308457995763520324445870948102949263877775497584054760497158326537335792146388648366114177007593328956924118418319275739632353191594453387879652599870389651225513292747237191910576581140979875178564643996775432369212686340937634701256531742720090707862076573656927802982916522800449151125383423786536963962428093775241125052468267036524868016182000589414372906589887706390764568207284517194419639434804494179991719679802018558134016380635414478145797855242553547832190103481157763251854840164355058995975985769838555381072358266395272966641344573901157253698380400545102420041471466840113567932233190336003741059798589685233494464593890701727290152873194138119002883265521313046452834605368678052080714083493091397900789659731401882568969572928177040189980980640350928062964055884893545955328699587607880103346703764555650147072283786535834117692624248917730631600867400249672324776413331643731810177882533753407063741388783963478345806451592298150690100306648619194938313829388225188765898270987233089737755436111019520155875060882028501149881726240726124706816586408446819512636553986871346457189829274477751187306811453502039126316755524694805912157652133100715995347956946383955895282033007808592348329884710768275911223156986649269833568497942815468872937335745116883465779079803606888738165840423882080212279922700473201065086670952769906759833187019147002330152731453943793864012260262265298576668478828821603394841554781199058543671006444640161357821652254253340806785911356329491892721906913287592364539110186991478886443348053774601395144943822419061105422514096707297381008486166574631297888575820591201735962180841231086695326508072628073115623581929066322174582994218773284713770093085058883747415489116556392349020920430436450919557823984935131399420723917914278807470247814688707690827548863514984114747021675813271527709044070270750723956361318647829209950270537450449756154491384637521636582744507997321500748830106111711001033052069649388469771589651719379666024351914091423295135549510492992079933230501025455445660043551562019844241950607823553706534288247686142729218010717200889546425726152456397491508336003717067235688666701110473546094744804766393421337831119855554369053034729)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1889953984019183346485864926225219059714690310893343071440928785452437382623245944]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 121 s19 13824 (Replay.Compact.unpack 121 13824 10020055979558216691863630886292679243125833671004368756368581405402273322146855318992191896467144227204648724689467635123775958032654017066525859394685632233238295042673048866153070428872500677574311018340547414679053651339343624959168004886067696539335197321648022898983253585867519297842677319264878763086554201733219846517128432479441433875000822917413791699603732372734240511529317570026702030683996475534697512085319832419319810198042794496815475079315306478264595124336427861673373498423846515085728883963513886303670313588245909413258237673501465845505059013169402043489884664793188191943114049834388368433166677212707983791993728732843584192705625018518082)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081371053252258943792282379054234954105277548127026907926737603044573192 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13944
  rw [show get s20 13944 = 61518081371053252258943792282379054234954105277548127026907926737603044573192 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081371053252258943792282379054234954105277548127026907926737603044573192)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081371053252258943792282379054234954105277548127026907926737603044573192 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081371053252258943792282379054234954105277548127026907926737603044573192 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b125 b127

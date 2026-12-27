import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4309255) (leaf 13745036271623))) (.fork (leaf 13745036271621) (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4325653) (leaf 4342037)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85218258296859))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4210975) (leaf 4342047))) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 70925010083873) (leaf 4227361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 61027123585039))) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 98410250559539) (leaf 31339772813363)))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4374837))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161687) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151))) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (leaf 66524816023577) (.fork (leaf 34638710399003) (leaf 67624059232283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 34638307647519) (leaf 35738356260921)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 792339658304644127970357018656))) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205625974773244248070))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232641437767) (leaf 4391239)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 51132727140421) (leaf 51132727140365)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62128917192783) (leaf 53331750412305))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))) (.fork (leaf 4342097) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 70926620958809)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100)) (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4325725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460480542))) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 866625127531766708720460546126) (leaf 4211039))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260191) (leaf 4342111)) (.fork (leaf 4391263) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (leaf 124802288099427) (.fork (leaf 124801751244899) (leaf 124802288115811))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124802288148579) (leaf 124801751212067)) (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808365607) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)))) (.fork (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897))) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4358505))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792233005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 62129856913457))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))) (.fork (.fork (leaf 70926889590901) (.fork (leaf 4325749) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 70926621122665) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964552763) (.fork (leaf 935920755438411884356153589818) (leaf 4358523)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 92918464454791))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4571535)))) (.fork (.fork (leaf 88520417992845) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4571537) (.fork (leaf 117110136348821) (leaf 117110136283269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 1005262323854377006304043515926))) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 87421711769627))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102814874558491) (leaf 102815008776219)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 96218610196615))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232573485))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 105015105871919))) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1074605100974805312646807699506) (leaf 4522419))) (.fork (leaf 4555187) (.fork (leaf 101716973494325) (leaf 134702591025205))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 1089462195056333739223231430712))) (.fork (leaf 4456889) (.fork (leaf 4571577) (leaf 105015911276699))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 106115691405487) (leaf 106115691307167))) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4489663) (leaf 106115691389089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4571585) (leaf 4596271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107132035269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107668971721) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)))) (.fork (.fork (leaf 4538835) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622493385))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 123709890978005))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))) (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 141302345490593)))) (.fork (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 141302345441441))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129208120270947) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588005) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789159081) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 141303419363565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 133605898215603))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4473333) (.fork (leaf 1242968575382764907675556167798) (leaf 4456951))) (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138005018271867) (leaf 138004481400955))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 1267728283084220674326203465856))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 1267728283084220674327277469824) (leaf 4424193))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2105473))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) :=
  ⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 131951059927056) (leaf 139647641436176))) (.fork (leaf 17046855806) (.fork (leaf 136349643374616) (leaf 139648178307096))))) :=
  ⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩,⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443))))) :=
  ⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 139649654702126))) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856))))) :=
  ⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 123158187999296) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))))) :=
  ⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 47 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))) (.fork (leaf 17047249022) (.fork (leaf 116561655005256) (leaf 136352864600136))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138551887888456) (leaf 139651399532616)) (.fork (leaf 113263388508236) (.fork (leaf 131955086458956) (leaf 139651667968076)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 117661971955796))))) :=
  ⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131955757547606)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) :=
  ⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩,⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139653010145376) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 138555109113976)))) (.fork (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091))))) :=
  ⟨⟨⟨(jointC h 47 0 62 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 55 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 62 0 (by decide)),⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482315) (leaf 2531339)) (.fork (leaf 2531467) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 1 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121291) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743755))) (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 3940363))))) :=
  ⟨⟨⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 35 1 (by decide))⟩⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 21543125008) (.fork (leaf 24764350480) (leaf 2236451)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2531363))) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2727971))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 20738064430))))) :=
  ⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301467182) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 23690903604))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 30670225460))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322292800) (leaf 22348824640)))) (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 26106921024) (.fork (leaf 30670323776) (leaf 31475630144))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2728003))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088579) (leaf 3121219)) (.fork (leaf 3285059) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776707))))) :=
  ⟨⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071619) (leaf 18859229256)))) (.fork (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 25301680200))) (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 18859278414))))) :=
  ⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 29328261198)))) (.fork (.fork (leaf 30670438478) (.fork (leaf 32281051214) (leaf 18322456660))) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 23691165780))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 25570213972) (.fork (leaf 28523003988) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 18859343958) (.fork (leaf 20738392150) (leaf 21543698518))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨(endpointC h 42 0 11 0 (by decide)),⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 28523020374) (.fork (leaf 30670504022) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 20738474080) (leaf 21543780448))) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 28523233392) (leaf 29328539760)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 31476023408) (leaf 32281329776))) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20336017528))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 25570508920) (.fork (leaf 28523298936) (leaf 30670782584))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩,⟨(endpointC h 59 0 38 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670815356) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18322800766) (leaf 18859671678)))) (.fork (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 20872937598))) (.fork (leaf 21544026238) (.fork (leaf 22349332606) (leaf 22483550334))))) :=
  ⟨⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 22 0 (by decide)),⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 26 0 (by decide))⟩⟩,⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 37 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (.fork (leaf 24765251710) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (.fork (leaf 26107428990) (leaf 26912735358))) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) :=
  ⟨⟨⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩,⟨(endpointC h 62 0 47 0 (by decide)),⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),⟨(endpointC h 62 0 1 1 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩,⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31073484926)))) (.fork (.fork (leaf 31476138110) (.fork (leaf 31610355838) (leaf 32281444478))) (.fork (leaf 32684097662) (.fork (leaf 33355186302) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 35 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 41 1 (by decide)),⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 50 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4309255) (leaf 13745036271623))) (.fork (leaf 13745036271621) (.fork (leaf 653673446877058981934644903940) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 4227337) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 4325653) (leaf 4342037)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 85214231765019) (.fork (leaf 85214097530891) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 4210975) (leaf 4342047))) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 70925010083873) (leaf 4227361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4260135))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))))) (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 61027123585039))) (.fork (leaf 96211495673871) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 98410250559539) (leaf 31339772813363)))) (.fork (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4374837))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 767558489956262898957153517590) (leaf 35738356228151))) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (leaf 66524816023577) (.fork (leaf 34638710399003) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 34638307647519) (leaf 35738356260921)))) (.fork (.fork (leaf 35738356260897) (.fork (leaf 70922862583869) (leaf 792339658304644127970357018656))) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205625974773244248070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437767) (leaf 4391239)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 51132727140421) (leaf 51132727140365)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 61029271330831) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62128917192783) (leaf 53331750412305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192721)))) (.fork (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329))) (.fork (leaf 4342097) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)))) (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 70926620958809)))) (.fork (.fork (leaf 52233044189211) (.fork (leaf 51133398212635) (leaf 67626206978075))) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100)) (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4342109) (leaf 4391261)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460480542))) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 866625127531766708720460546126) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4342111)) (.fork (leaf 4391263) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))) (.fork (leaf 124802288099427) (.fork (leaf 124801751244899) (leaf 124802288115811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124802288148579) (leaf 124801751212067)) (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)))) (.fork (.fork (leaf 891386950410702958152473182248) (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897))) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4358505))))) (.fork (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792233005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076)))) (.fork (.fork (leaf 70926889590901) (.fork (leaf 4325749) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 70926621139049)) (.fork (leaf 70926621122665) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964552763) (.fork (leaf 935920755438411884356153589818) (leaf 4358523)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))))) (.fork (.fork (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4571535)))) (.fork (.fork (leaf 88520417992845) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4571537) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237)))) (.fork (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 1005262323854377006304043515926))) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 87421711769627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102814874558491) (leaf 102815008776219)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033818471898054197563752480) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))))) (.fork (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160357))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 105015105871919))) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647)))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1074605100974805312646807699506) (leaf 4522419))) (.fork (leaf 4555187) (.fork (leaf 101716973494325) (leaf 134702591025205)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 1089462195056333739223231430712))) (.fork (leaf 4456889) (.fork (leaf 4571577) (leaf 105015911276699))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (.fork (leaf 106115691405487) (leaf 106115691307167))) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4489663) (leaf 106115691389089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4571585) (leaf 4596271))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107132035269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107668971721) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669796396540917596242) (leaf 4522451)))) (.fork (.fork (leaf 4538835) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4522453)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622493385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596068440) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103053717709))) (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 141302345490593)))) (.fork (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 141302345441441))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129208120270947) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4588005) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 141303419363565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005287166179))) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 133605898215603)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 4473333) (.fork (leaf 1242968575382764907675556167798) (leaf 4456951))) (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 4497955))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138005018271867) (leaf 138004481400955))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303419248833) (leaf 1267728283084220674326203465856))) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 1267728283084220674327277469824) (leaf 4424193))))) (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2105473))))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 131951059927056) (leaf 139647641436176))) (.fork (leaf 17046855806) (.fork (leaf 136349643374616) (leaf 139648178307096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 139649654702126))) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 113262583201856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 123158187999296) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 16912449603) (.fork (leaf 16913031292) (leaf 17046683715))) (.fork (leaf 17047249022) (.fork (leaf 116561655005256) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 139651399532616)) (.fork (leaf 113263388508236) (.fork (leaf 131955086458956) (leaf 139651667968076)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131955757547606)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 139652339056726))) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139653010145376) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 138555109113976)))) (.fork (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091))))) (.fork (.fork (.fork (leaf 2482315) (leaf 2531339)) (.fork (leaf 2531467) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121163)))))) (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3743755))) (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 3940363))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 21543125008) (.fork (leaf 24764350480) (leaf 2236451)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2531363))) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2727971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 20738064430)))))) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30670176302) (leaf 32280789038)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 23690903604))) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322292800) (leaf 22348824640)))) (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 26106921024) (.fork (leaf 30670323776) (leaf 31475630144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2302147) (leaf 2531395)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2728003))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3088579) (leaf 3121219)) (.fork (leaf 3285059) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776707)))))) (.fork (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071619) (leaf 18859229256)))) (.fork (.fork (leaf 20738277448) (.fork (leaf 21543583816) (leaf 25301680200))) (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 18859278414))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25301729358) (.fork (leaf 28522954830) (leaf 29328261198)))) (.fork (.fork (leaf 30670438478) (.fork (leaf 32281051214) (leaf 18322456660))) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 23691165780)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 25570213972) (.fork (leaf 28523003988) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 18859343958) (.fork (leaf 20738392150) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 28523020374) (.fork (leaf 30670504022) (leaf 32281116758)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 20738474080) (leaf 21543780448))) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536)))))) (.fork (.fork (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 28523233392) (leaf 29328539760)))) (.fork (.fork (leaf 30670717040) (.fork (leaf 31476023408) (leaf 32281329776))) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 25570508920) (.fork (leaf 28523298936) (leaf 30670782584))) (.fork (leaf 31073435768) (.fork (leaf 32281395320) (leaf 33355137144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 20738703484) (leaf 21544009852)))) (.fork (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444))))) (.fork (.fork (.fork (leaf 30670815356) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18322800766) (leaf 18859671678)))) (.fork (.fork (leaf 20336066686) (.fork (leaf 20738719870) (leaf 20872937598))) (.fork (leaf 21544026238) (.fork (leaf 22349332606) (leaf 22483550334)))))) (.fork (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (.fork (leaf 24765251710) (leaf 25302122622)))) (.fork (.fork (leaf 25570558078) (.fork (leaf 26107428990) (leaf 26912735358))) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31073484926)))) (.fork (.fork (leaf 31476138110) (.fork (leaf 31610355838) (leaf 32281444478))) (.fork (leaf 32684097662) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,35421460036242077421573,43893531317140859200334999466348551,29856974738307892275596510602104841,29856945013238511299420266272559114,186104251986542214890497126556064026636,36348583872420101510567642270797840,337644439144631823594504201035474407443,186104251986542214890497141950568992788,186104251986539797038821883895200616470,204715715923834479875035254791665913881,252573765106094788093570493781053444123,22717804197570936019325552790081566,2795589178279578608743152335584827031729545696354209435682,43567507215594198805125342282715172,42512821916204311943080085215842342,252573765106100831984798803976665862187,3763488851832612090560235606065,180786690887057399296261375476134842419,4536095224758256227553485590580,32886730854116157514563312765433374896712696565816,29856974738307891843248747082846268,40161567950068951842328705229721664,1644360053834124851059899494347431228936258,38944762046103104174287087970193477,22717804196366732980586534314741833,22068687851214777970012097658523725,233962301564917945434038904101108486223,204715716399240931661029344854877540433,13738239170499473369203402596375472641592135762,43567269502090665129625028923592789,4753999269073820604872522731606,233962301535226727747133575536386150488,180786691055414826935007800800579948635,22717804196366732980586532435136605,180786691055417244786286724495748370527,3169205089899514502266808701024,281811994949073091083036218040371122273,34400878286054996355003299541553252,140940972134,3644650234838908657026756776041,36602664120129122504814,2439314167801031911181859215795346656301169,281815159004971260743622292214492958836,3644650234838908665822849798261,41216362200273177183272971102195832,337644682622678749505226878858565652603,24989711405599679413259709092335741,42269670743487100654289191162679425,29856974738307892383682901658996866,146314006661,139865002118,149533528199,140938743946,142013272205,3644632100508856551023087980688,310731423982984743921651857,3288099320137791868688260272275,3288099321908733349556975440020,30507200271690417960916900147597462,2991094064391856910206391095448,3268289863133344097525284802713,26854801702185222375792807223038107,28337441763843861024925,10397551317006367000822953176407099044461141174114772586657,28558900489821458316007685877665955,299847991616647197483339940,329668097554835392535778668967513034919,3169281252668872079474821173418,25962752021863400093065534578921645,25962752094399687139706233443356846,212692057335377215059369014069516308656,3624840776063483376198047174834,265862476112590165051119559366939250868,265862232723678548598829126245079847094,25962722379003041012121119165550780,3169205088866370713557492830397,2177964678688214697677821434983189379027134,26936109646286007343011323707789504,43162096766047774152942870219264193,186104251986539797038821883895201075394,34887626399937359663897861271523523,244597423605431251298635693903765213380,220668398865760987745790957904384790726,43242750948432238402841872903016648,285803329997958015855437189731939979466,30830530399284353119650688324735179,252567355894381476621443718037472710861,268524663859532587856452463903550083282,309730732342958201658389390558654697684,30507200271690417996945696361287894,25151990551125033309005753065607383,265862476172014914599720371986606067928,29856945013239396743135804331036889,29856945013238511299349896722157788,25962722349988821341376621411569887,51026217428439573146002515154119573955907957744179712616239330,244597423605431250413191978365706735845,2341300877963929563555027474510490168103142,4575694797429831507103958143209,25962752089568706389893164498194668,760349891013496714025773096096321950924712764856275182,4912455596463784758257670164720,2911758289621937579575088451825,25962682735907564155164629111148787,36348465030176330186136438178844917,760341120219373510069379499691123885335545539798700279,180786691213871151963536491380830638329,2341300881777161219535163002771723456516346,38944762046103104066176506045403388,311059879228909325849004238567654428925,34887794776707811614253449079099647,244597423605431251003163465779297947905,25962752089563983807211123655053571,904032306555553959086944797447808493758212629883982086,4536095224758220198756466626823,4952060006904763897976056320264,122047429718497046194311240301905140033911867412749,42594189297145527381072347183255823,35374632025900666463176820036079889,1436882652777240755006518861403308739207581226020245780,2504646385162247045344412018594736892186903,32778889669976225331238991000703256,4912455596463820795857493037337,244587769029903480873579303445681705244,29856974723800339286011030179057951,212692057454238801643915383324452229409,370210605675735188022168430346980233506,329669314529127012267078770800868200739,423392878260589284032514761654786113832665909216284528699682334020360928366888,44542568424457712653901311507501354,40242836246231324181125711494943020,212692057454248473050364196373801210158,41945152189828673927506035142103345,10544766670265815057580245487241964792448763014180277588277,32941148910537959254101271706014006,3424329589804749168920475707445030308054542324329608958339328795054391,204715715923870748239973569215937515833,30830530399281991810323858977591612,30830976061325863755319075577106751,30830976061325863755319076650914114,37321971173552990790660860997407043,2693952182760441666778899550534,3268289863133308068728265838919,40242687689799242288995239051301194,364893693692595524530553202105858855245,30830530399284353119650679734309199,92814275324935894278573482738268549312776205439314,2373977959347879584934389398718513078210902,233962301564917944991317048545599983960,24502874146735860711267074377716057,760345504724263732682749371539756632200796480254185821,3486193907448872446047302979934,220668398984582678007402633110841856353,30507200263227051563690982521868644,1481023850745307100354381416260042962178405,1101580559825538042718301262144090851154053824177017192,26936099741556029352577140663914860,383589347423446207465509247090290748215618569991364627249096826631995402752368,265862475865002157194043504385235358066,249914984625692740376979467476850610547,38944454997077333451023074685096308,25962752089563983933327306921513334,760336735714396183146175939685324353617021030931829114,180786690887057403723516010550748516731,206045106109543777467506061348937240957,34401264537855543892709526683783552,42837340469862738669863241236418951,43486615319706200879726026239840650,364229079932416571308440481596694270351,366887535923986403054248095717254959504,45110475893359959425771834543509906,45434994447018386152554990564086163,138791063956,138791326101,138791981463,138792112536,138792636825,41944676733798531495709248820711834,41944914447302065171209562179834267,139867361692,42269195287456958222492404841288094,42269433000960491897992718200410527,145237447072,145239019937,145238626722,145238757795,359576781709455861038937973864737477028,359576781947169365753277156885713064357,146312368551,146312434088,362235237701025692784745587985298166185,140937826730,42593713841115384949275560861864363,142011306413,142013010350,142013206959,142013403568,142014190002,142014386611,142014452148,42918232394773811676058716882440629,42918707850803954107855503203832246,143087669687,143085310392,143087145401,143085048250,143085179323,143086752189,143086948798,143087014335,143087538624,143087604161,43242988661935772078342186262139330,144159052227,144159969732,144160362950,147385389511,147386438088,147384996297,147386044874,147385913803,147387486668,147384340942,148457951695,148461097424,148459786705,148459983314,148459917779,367552149684165356276360816226419544533,149531693526,149534314967,149533856217,150607008218,150605435355,150606221788,150606418397,150605959646,150605369824,150605566433,150606746082,372869061667305019767976044467540922851,372869061905018524482315227488516510180,43567923175537542188611362084786661,42188739131948003989034980151103974,42918905877679464124297081197400551,42837994143311386508185462827782632,41945587930209488362755018442871273,43243662144843195269887642525176298,8762595218031459531729811590746603,42269611266746657269405941041074668,42270799756893072633023721590886893,42919836864209926086590033632039406,43811946032154885476094455557788143,44217594224227918884573400583508464,44542112777886345611356556604084721,44866631331544772338139712624660978,45191149885203199064922868645237235,45515668438861625791706024665813492,168827858498169851994921370342022844917,130279922101853633253984182421229277686,44461379309302662587322272380752375,19148456740462739700920832449974776,168831103921424778598484417481879261689,45435014256477161523720047385776634,168831915713052648785145562319149011451,25963197756440607443559670334099964,40242836246231619887554211526119933,2363089587490082194938755411020796789330430,26936753373896771997326899487871487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22913364405317875754941507330308800283026591723018873638941516985960352029968879424185441030290272330083587031350294376340838194924281575188054368350378088453291651194163240767537924339484978459798039152877962775865466129328784490987083055942976276125434854319362448686676413989523295843750679547514506609727808214973717288791472200861237679677285696923582409399321361878646992310964653402088375672759281762892774666566671848287413238386833849678803785033185900764287501115199633911292501798288166345927215622672653935952086080445543882438474829149978191537709743270064008262498600790220027781945737075504968630918697025317959216312307530575459328434994075412197289539874060408002079856926074781679219628904560720369218433975896547087246568138016027147966061908066226296671672466705715380377587468255475677409053193883808682075567250266288449281425226593252894984384142924924712668480140897969542316595589992965891984591128282515763485085441718297729199675769669609178705531454064349555048782058019003051602585827540132904825697956374126494282003488615176039676871099143823837293274369569763582323334160667391936060355672678268791237955093959802590199711614235580658470278730189700565045818806161281579857279039419525613630120370138572838271460426691011063785240167631073729142268346349796843192715137409309487737897671131975349740241181962418919236344109071180896357827165028260289183908248854572970668049623679610145841225340996818839788276699173314861301914525946930963547771533434526022337071033840940497934545016831546859887200086652897040528391919983221877896815006171660884929720622487778313553206323012391231171957713173132913921720182079463824283042574495517807671281070573858990597696782952192795649420515446414219664722944582033456165804169195380078678859889796593541103581905767817005464145230417975019661812042504173215024721720769166282177812569771053053433198668699944232257714362756361935575117045180447493659247365109287444571976422297836418036253702178379454070634679374245520251615049895196436177958480195152318441768488407772267529676890159848017391262173668416165454408935893305751457584859016964418729718745986445838715509674661711525858405659891498828785519044425840612766856221297242847117668244994931323333684061530711529405814874017648407059466123674842873707163283501808621130415386892171735006409521953658953377418681067184828973690433903384259635631435555697304662116906771618870050968499584173270949451146174728224057644451785102863127562173197525938843962631856853485018784063525075064500699667700547326143878137809360500627062198452722452838646241516308545076739461603975702749277487230148834859829174891713429474898119349601380744295935825116166448410961257067521223559378370607066928489679868496269247500999058780199870242664040446061657260143366415593220365496282888786813697688265699632218374452314742425354247297770261642496232574942990026234974885672247333154820919460315898783287915004947621331080118481138448182355141065181874153100719361750111115115387393360416673224704659336540081302719713188098318976675532541208691382580113680056312756252984203541314729987454562086222643118612176037209558386071457160913447790933133573898354413866635817342367293743041751298720170173042975065218508667936682088986540630158871824032973628560651276528582519836379289657097431407260900710488268653876369082470856607864526929424771032320592312762198314527608199527365730871367914974922245674942919350917922424268947044548393847063523626023095165868306834186338427426995883198328663426157894138476737464329513580586950277054528422123404360526539502075569326812050623344738555817895544223205810472241176796145555151560763481786198602164401127231032052794730005603114018058167430790302800806238892126547350558242407738582744747001278105046353091863746174689825474533494613791875108110975312686851669315204110458461014855955074353071509812649141651863131153382941712884320737367531571896891908521956244248617637420684203829889812192079176197654626064231387158097139433324172362098866326409912585927499003908286727678838922719483298279809546838910508165594461627460629430334321801671902648465621614)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32778889631290599103570857410105856,37159692081219635016118158491750913,5031294213900534324130001359363,3644646608061341711345616720388,37159692081219339868212979138925061,3169281252668872081673844429318,2852329916837526664636671988231,4437086614293784211702045217288,4437010451524426632295009489417,4437086614293820249297304687114,30830500683885788332523516058833419,3486193907448908483642562449932,30830500677841897104213320446415373,5070913132336882697304813867534,5070913132336882697309108834831,5070913132336882697309109883408,3763492480381300689683561189905,2614616411532981747643557483026,3466384448821147227396076671507,3466384448821147227393929187860,3466384448821147227396078244373,3486156430305742534773857849878,3486193907448908483642564022807,3486193907448908474844321944088,3644650234838872628229737812505,3486193907448908483640414966298,3624840776211147409582806471195,4417277155518394959670354579996,2674044787859293618926168248861,3327698894432680633322242052638,4753961791930654664802058637855,4753999269073784576075503768096,3327718239459457803828834079265,4912455596463784758257938600482,3307908780684068547398021354020,3307889435804919377075756274213,3307908780684086572792720855590,4674761435005335321266384278055,3466384448673483194015612342824,2733473164185317259833700913705,4357848780225334956892925727274,216680227991626146631373964474400739883,3446574989898129970780940669484,3684254645279851767947855532589,41216362200272439403626001102967342,3446541139975180761164048896560,3565412399737351657696087249457,4575694797429831507103957062194,4575714142308998702820923478579,3565402728330794740662689600053,3288099321908733349558586053174,3288099321908679299764377227831,4555904681762703998716461060665,4555904683533645479585176228410,3565412400770423369019350585915,4753999269073820613670764810812,4753999269073820613670763237949,4575714142308998702820921643582,4575714142308998702819847901759,4753999269073820613668615754305,4912437462133768681051288769091,4892646137688395506226247963204,4120096588261364548656664416837,4120135278462438790265752261190,4120135273887592216790255014473,3446574990340905884941785371210,3565412400770423373417397097035,4120135278462438794663798772300,4437086614293820240499064181325,4437086614293820249297305211470,4437086614293820249295157203535,3169281252668908119269104423504,3644650234838908665829293298257,3644650234838908665829292249682,3307908780684086572791647113811,4555904683533591429792578015828,4555904683533645479586786841173,4476666848432160529054062219864,3486193907448908468247252177497,25962603507745050016945417319617114,40242687689799242252902669551702619,26936159182022499016046890506031708,29856974723800339592255804840251997,29856974723799454148540266781774430,3169272794910591342927906902623,305742966938750860027394045238614332000,25962722379003041012127721604518497,25962722369331634563314672255537762,4555904684271605314527447880291,41216391921713714539212265485668965,26936278003712760627722096963097190,28558900489821458225922484426281575,28559851261624356414445016544875112,244597423605431251003163463579737821801,28559851265248772581947881634042474,760336735714396183146176058533612754111600567121285739,1269232338501753784280145374108639786889889920920588908,1287202962678927056298359362745851655836206944544625261,175400714450346771851381695739424308123924785664622,265862475865004575045682733644121641584,38944454997077481061004461380473467,38944771949623418457329287430148733,12163153856342387330883731875086823016473211476660699271806,2308633109533045621389528261846635585475199,265862394982955378107340423002442961537,220660853759855111717377115745044271747,249914984625692740376979467482219418244,372202987712335879953086845153663128200,30830976061325863755319075576910477,252563705030931376126233574522846286479,2945652996332086832664116297946428484817554,6228714456837420162823453466261041760933744854430121923220,2983764622806425916698300376969265524183702,265862395022569459069324686621476655768,29856974723800339718400574065513114,249914984625687902164655577960015368859,28558900489820572638091760171455132,303082807244587407241764982834264806046,37321812696675042520708286523019936,51026438107797457833998108786881445888919152082764960601412259,303081428020921273522829946884962128548,2814898823222011153470953464510555282018981,36997413005813602061590891610772135,30830530399283615249872336041448105,37484250257423127868046414793085610,265863855375867962913309200399693517483,37321812696675042628810070742700717,96427563187681249660379117067344543429179911622976408907059890,3288214172222996153545508917939,3479275619725248328983523385117586881175982773,244591987919657472651178308204752179894,38944762012251852933385782236811959,18912333322331181515754800965945748105815397049,38944762012252443301271329315492539,38944762012252295673273344550507196,2874788520043643710325391624171279861748413,249914984625692740377231704237939528384,24442999813296436505318398341138542799347356353,25962752094399687247816819930993346,25962752094407951443202838046872259,2989209139297966947522438753201266093920964,2983764625646537728249396515536126483567302,3054543353746787132507406677828165590520520,38944762046103104012139907586724553,37484091789007808107531414598554314,1677031144686099795064038543006562897466060,25962752094399687139712835882324685,3644650234838800511252675728080,26773880095735248403402004212552402,30830530399283615249887734573470419,92815479592420474368017054508258833668031429677782,92815613369661100180999679143036698266698789098199,92815524264696251105940103136656757633790423012057,8141604095638547892120304075643675190909192072249525736159,26286993318060046824709804441834208,204715715834672574343773432228915319521,265862475865002155865607695309296112354,8141586134879372922817173994998779313848241154857617167079,204715715923870747649659740058528387816,174443973988401363246565036099699655027577094983116954663274222313,36997412994932088985341109347816171,3288099320875715681430851162860,43486476661956663344217073532375789,32453885830526723783090145503744751,37322139533397595678552304642298609,34238985495089327422093531833012978,37159860451945310204367207345001204,3010987210212751952273990880151396398600950,28558900523671823897003079251268343,3005542694857550762757587873009091034944249,92815613478567410360157761855444102863691320333051,25962752021863400093087530986476288,265862475855098635551324661907001447169,265862476172013705378482625205320028930,37322139518890485843187749662102277,751327671079381300143742187551609514912241527158018822,5715926698199603072784978719195170321350348924670300194933739407807241,29856974723799896564089489206973195,281815159173344405303593612030386639628,303082807254484882779267842521732223758,4753999269073712500858944394000,303082807254493345407687254275701084945,4575714142308980684023291908883,37321971167507623768772758745551636,268524664176451282985383825773166531350,51026217428439573146002507843933633392223205423828733330920215,3644784427818549221708359275288,16414829489969283978913743081716961676645405467,903473603666621248640077802340663536613577856443545532011617981212,249914984625692740376979487273428685598,24487601273116629221458566622823972569463329567,38944762046103104048166506657518369,29856905399157254167244872430818082,212690516020829156466243086382749717283,249914984625687902164637563561505952548,37484250253796350409202527539335973,303082807244587407241764982818158678823,24487601273117197495416960667134620496052556584,28558900489820572764194761377583913,45191318289781158529746954191278891,6228786307182565075845311304769719412675682133601303860013,4555925234239507208155616023343,36997412993724048717548217946084145,249914984625687903935543013434178900786,41216391921714895220887385137386293,25962752021863252519134941309997879,134470283546630348015702813886870229444198434116411,1677031148742631301095789977472634523882301,29856974723799896564157659196330815,40242836246231619437187652528804673,233951997744301676672700013427665900354,337644682622688423272516633379289797443,4912455596463820727671933408070,22068687851214777970012093631697735,40242836246230734317731287641002825,116932263533857540553692416912386727294233739727694,11330096293040006539402480719477573655202960207,38944762012252443247225932884710224,40242836246231324307288075592307537,2703965711783543760327469994837,19148842992262549350840910433325910,29939332398731998819752833281168218,446096283949101959950209885,353583896776798888393265819896591225695,11683460271360928952060639893885794,4575694797429831498292830638947,138253991962742876746046859520825103205,760346967697946270602603762683033794519740114804872038,2337505251030925999026462626665,3486175773561578226605655364460,51025628830409587632289772642438885905248468915489325086348141,2814898825899734948486219871193763530478446,41297402677987046171928926058320752,236968727547448260767086522290024252662352056466834517009813836661,289791500574969112473386972039515607926,180791640716103037802978328794078909304,180786690877151461277913056608269046650,269408099157023010857464874322448136472502234062623614,337644682622696886934710375181049500543,3644641772358171363418626855809,285803329829580036330057194135986017155,303083537579696609788990885333387449220,36347989618887069809970807240135558,121319087369427989526499044688662689905019254313864,40242836260739172444772137492321161,29856945013239396436858044321010570,903467175914444207197719948395321290676316356553928366096687305612,204715715923878005484186006542571312013,200727545634048443732645679314963469199,993845963730354090201080174089524756296421469681980304,265862394982954168886535065768265520017,40729594281769365617581106336043922,303083537579696611560004540344373089171,157129178440825475785569305188822543174088672088981,40242687689799242252957645939315607,186112527843532957567920328392394937242,249914984625692740377231662456496755612,29856945013238510993142506262533021,249914984625692740376979467473628468127,29856974738307892383735677410907041,22068687852419423748623281525494691,186112527843532962585957180180877546405,877110178112268768862136290553232840596446330721768513446757897130,877110178112268768862136290553232840596446330721768528840457556910,186112527843532957715494280982608221103,36348613544293647100473243922863025,2308629782974481707271758689410057663419314,506871652715081234902658388511239532956534276449362654537688814516,760338927966786844621247127364868306514914787930870710,30830530399283615249872344632398775,181245382982185712364823453995543567656016969896891,30507200263227494501776518104748989,41525058314871075358059922068580395766831135372355892914872189515706930115,212690515951494842859704873955001111492,329669314529122173022133540928552866757,1287202962679106736687261877917840783126101621098419142,1524633828094222029504456422040707677819848,353584464694173729691511836379152716746,3763488853013491957046961411019,418008983130462545034237757256473426038499925034154290285471699916,353584464743682867896637870471059149773,249914984625692740376979465274605212622,30507200271690417996945697166496720,3644650234838872628229469377490,22068856289649154070303106226590678,206045106139284562441307294615890334680,252563705030939839788697532302248219609,25962752089563983933305310782460890,186104252313394660267135303733100155868,25962682755250377395114879172907997,269408099157033899893044085076450046244453651451057119,186112527843532957715476266583561868258,46824871511653558779347875474421150159895596312693207802801991975567627244,309730732342969082876227689542533977069,1502723302341950000475438147745099728807613035531867119,289786957275600183955413381805773591537,281815159173344405303521543444453659634,26936099727048771907200412662764532,12489800319747866538884340917679774812030407673,186112527843532957715494258991839089660,4437086614293820233901189403645,186104251986542216218662715257657103359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22980772304303312592363350868455367360729915342393677187882078899478419694876958692832628471576429870286984615013146038723087006008696168703634453106992954594511691285920661769315316866585752114378970291027941317939514625643877665627379788078236065083020870507455142465318213892985553469768782387643640913958902239399075069124094193004830747490706563623781672557242332816803879811906310087609962947769971822424858352980466904135626473169275733033120576810451002908460854357616884747727969771287694036038099003689050268490549433558595873348699255780256998102324708466560187030697846979596642467919716878591884804553036431977869855931978120914053184125487044894447127597972198161079791515012162281687534177951711350851143455555285501171215626800011102742667905249237360687178963325654765801186970227132633629647601764556799292778453240177560347296877615617773176325587603758246006739009323537324520827936043856437582936509060281383805152719266982294702282064479802274861981173949706436262443256692602635760207169973685123460918248857825011298075995090388235471248539544266225578548972723180544059008885070300679667546797411720344753914150047910923702797521787434999441720632376280570314639852739871819273688453090714518901814818079004932552724543217794815273153725358132331701273303340066183538487536443112490289991541844770779130535950070491031438257486822052959092901924037887491555212791421926669966540114677832064910497229722336646764109465787781053948518636999535224228207989133433834108757742654350284464950774268386188417679436293349839401103729611781516661664746069261236536700048063319831381204407171847423163861497467905536734694384794100064644891865661651524885244526895705019208793951475596730803035415959525653454324309533357297911629855506231999215302959930000094941279826748036076806756503840650057322112422494392648081980105267778681890373911583643373416524399752507890763415576241553818731306346264055460274520733709790284270191493634247347691409960206715261622510569776097041840017948742805488031597091472177658090453019588987602412372666647643518857069475679088505701614113230002600086894660515015365456449341071500270470990689376585358425806209998937217802402770787405177399282428692306025261858299771037588049572017931956059150141526467736940899979290221865177631383664097915867503191434423940910422031656932842872424196307520518416622099856950550880971462685064206285526378200526515679936800255469825136413143723039917081311045881615796639612215192254566437365829092949936246547540480467171779447389642861230164407891748830168774228343066976332671753330314802462352372709913889624205197636041965457048249394736083769438811969499070246129354616044157174640323946910095888761397196833307410554640701445208383181020384967787429319148463745287114124435009621078192219890190017542821990375954123291628355077637131712483341782805208220191715392743269815257453506734600667337629357118314266532670629036264833342938212518395064914597874354850694095584388707705850390174053203649261181277791887050486407607932919807774489401745065339568608977205235656144370329033180657513599858088829433775662869443606042608213386181947787266579233051166141537066772621756499777542303481103206464389554071829575191827693855557267465051051948478149217003178013041277149203714589521956516529594566979137814913052971196548316248434547828584887305578706856576122493861588818297518232553774583522623226960046515875603308774235613913618975623147947808330432437944981834791269459237317315164268409777266411288164158018851572465438282658191992715160180293668908544495259636979981624252503899937828027591725882799657003984957202700438539026232822502371671417687167991757509117831272027851647183941730114410597121571985782190061990912233050878084852664082335838529312488860222231911875851852915547693892045089836984370005211150633265707554382834204130664330141689176537626931761928493040847743956211019610828277062129415606715778274388386583363562915498968854767250417694282466256474006179431048174924566156136527690408784883677145076563094314177273467783125177297489777120629616973773283329703531743669013091377221483519276767629789305127754)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1524633828094221989609904536887531498247168,180789044280397931634582743388680098818,2047303554053635309039967933707229289092101,22717804256813466701143979221193735,22124680539817591831485038769703506774580433928,25962752079892577412450068075025417,303082807254493345260005092149665469454,348267877318712142683245419468543038480,2308629782568744379888528384419723834823703,249914984625687903788257293418871165977,212690515951494842859830994535776785434,51026487198542791141874726225649425525028707017680995911308315,281811994919364948582176132473665360925,1524633828094222000490236751289607484871715,41468604950067456087093,25962128092829455029901055595910199,28558900489821015504066916299674681,28558593473437275036170014327575614,220660610242190476886619678899851105344,2693930422095688636439908979779,521084514452082658616742987,12849400487547639680165999342751709404168841575841646580812,25962752021862366931282220647486544,1677031148742581715794372663842404775367761,186112527843532957568442796535563949140,1524633828094222029504604518406456083158102,28558900489820572638091759902823511,30507200268063640538101809642476633,30507200413134738891877101816517722,204715715834672573900997489475398571100,29857420400348812579478538015904861,28315135193648142646317009315632222,75533640960566232948077717130444599469962616627276478637806688,340173277715423849333226881585810602121872683574123804898228511275584320214115,22068687851210498055109441380160614,28558900523671824005089457423029360,5877966123618708124673483716254079953046857996860332274122132233688177,38944762012252443193167342312887410,281815159173355286373839906644562285683,26449272401929003310474641363014776,36348613544294975410161736666748029,92814542933886252825460944645216400648388741108862,6228714463779597514417037719306912500573328946035108549764,180786691213873569667601768049503638662,38944762031595994230822947792098441,717525161574549329067330228589518008473068374864370425005232395402,10691814410114751659660410871016244516756666930307396146319,30507200413135771963568633870554256,227315350190566762419493051415436924052,4912455596463658604682418623637,212690516020814649356425727430185981079,10691814410114751659660410871016244516756666923710057059481,25962603507745050016945417319388314,249914984556359634810817154145587041435,3169243775968373949579543352479,2896650335486922270927977336381814061733024,329669314529129429085700331937922978978,3644646608061341673967591003299,25962722379007763540757770020623525,281815889647099267244372945263656178854,4282249478101933452294198662470003727112934567,265862394982954168886372903193915430057,265862475835275876673440246468148991147,249914984556357215335738345605862003886,30507200268063640285858442892842161,29208918073457376189238369511019699,5110366402697681060245363627190,281815159173344404860799685675424421048,281815159173344406041463374981989930169,285803573386873259675482277098955412666,4753999269073820598275452966076,3486193907448872446047034545342,25962128094038233131441306458690753,249914984595977343288292189362085074114,204715716399240931513455381269547979972,249914984556357216664030039499899409605,249914984556353588558279495118852101319,3005542694289365972313261200399108604368073,13535766957514602855769062437009804349227656935853673878732,1005799587227802531683960924766967008064160680210863309,2373971977172702969828856531301739093693647,3005542694289365978359956351844898689717457,265859879686846611030567468710196942041,343610791803286033674377261040223229147,22068687892318255800852101250421982,305743048296170241419773709269246285025,2482854357028740152473468802026570443396322,4536115777825355249546074100963,54455112777958980424932,37159692092101738334143883918808294,1426203646406363384273394832615,21905774902143333542426947486848232,23853123972656866553195402505589993,3288105366537777359709937374446,3169277632975053047279622984943,3644650234838854561045811729649,3644646608061449760358647895282,4437010451524300507314308257011,3169277634155644652601455580404,4437086614293658086721343984885,3644632100508784434046025897206,3644650234838854558846250685687,186112527843532957715494280982608614648,186112527843532957715494280982071350521,186112527843532952992695430557966013690,186112527843532957715440237787079775483,186112527843532957568442796535563162876,3486190283032686928783437370621,29856974723800044120025480812860671,3486193907448854431648526537984,30507200268063640285865039963526401,32453915507237153225034192329905410,5239102497590665219607001961731,5239046876671308893378708739332,5229169955971864506967905408261,5397655544949697129464526443782,5348137943378281918468561474823,5556111869978225804651614344456,5278689975690066856800156062985,5149915193842761513585971795210,5120233650661538181613068162315,5159874335076400882013458011404,5476883707463961467058070394126,5318272621038750063339484910863,92815791955315706860669404624393701683093110199570,2693952182761000181303219721491,25962752094399687139728229582411029,30507200268063640285884827950683414,34400957528725801118401359754040599,29856905399157844589160423312758040,30507200263227199299770959759447321,265862475855098636879760462186579236122,265863855375866753692341680591165986075,20609364711065997166155464150291740,20608869445577374511098800090584349,15903310803448929840574241018221854,92815613549351460159653088423135823519259230672159,92815613549338165932336335350618446767886352454944,249914984595977342549972029067302180130,265862476172011286936547585587996529955,22068687872975737888951016173573413,16414829489969284127477428128339126327112668454,760349891013496713360023352633017666443799748428109095,1652315302430981793917121879517798382528120207743849768,1484759992229295328476936901707767183290829680346141993,993848156205877428237179536917616913653569662451258667,110282352043636777697210329028694106458775742870877256352535853,1269244030291975666557491664586777901715683176440403246,32887310717063413337113088666322112093838343509295,5715926698199603072784978719195170321593817071703854685060356520547635,528338069369770433664980277,513830959534394883568506166,55635704398676391728439,330041766593454182076880184,26773830569670458128924066040616250,26773830569670458164952863059580219,8762981469831269181649889574098236,3644641772358171295239509677373,1383058422690816199048398107151565886264639,6228813244119153518729555886327604694131897564620474225985,993845969037969559076463646693601009167681156938831170,107068475715638961001730801335310707952879008748827105365693764,107068475715638961001730801335310707952879008748842499065353541,618771587533817818135916025468414958817227061183837236127427728710,4753999269073820613670762747208,37159692092102476203906832300873033,28558593473437274946095822220039499,28558900509164714061631926932870476,26773880087272767395863820668867917,54778729941688971647472949587156406243685340311961030774904701877297386836,309405621601275018423744031834766581426106224663329696858245243766698917598554,2700651024622558960846742299249443842987356,388070205934956382462776671,29856905399157844589200000361731431,249914984625687903788257317617523234153,307104498373771494882153836,1524633828094222029504603941899517848360303,249914984595977341221968587545823057265,40242836246231324613532849448195443,307102727558389216710104436,99063207286,101210690935,180786690887057399443330880924664698232,25962682755250377395092883033855353,307098004867506436405859706,307098595055344753263908219,28558900518836120600516969098122622,244591987919657471765518364900140160383,307092691088311704374089088,307098594983146421737624961,2896563935017990779398043879188531699062146,106870600178746003567644729227627030779574972110519428736685443,12489800319747866538846859789620732070316971396,307098004867629581708170629,307100366086913007689274758,307100366303112178082125191,307099775971259828217976200,307104498445846681106126217,307100366303098983942591882,307102727774482833986688395,307104498661913910103643532,307102727270018103070037389,307102727270141248372348302,307100366086899813549741455,307098004759420045348967824,2504647050344152403077079913676192255219089,305743048296184749415052800357401236882,307099480607159876518811027,307099775682994267694175636,37159692092101738279995128829875605,307101841790401311341417878,35421459800942293980567,307092691016236518150116760,307092691304484486487872921,305743048296184748529609084819342759322,305743048296184749415160886748458128795,307102137334557287205180828,307102137442643678262072733,36672854840491326939714692990801310,307096824095715345620669855,307100956238586188086515104,329669152269852600904850143745189221793,1436882653580127475173593966912268133070350720778507682,17841979199965359313391569678112362259917837731,20518068658351964124077790104655660236748002724,2613538739745701888620248441083411248321957,305743048296190794782110708444204242342,2700649695394632506617550450498360368829863,96427563187691845948663179021951644006692980530043678270854568,2504647050344152395822491978320289472091561,305743048464536131243695227041122489770,2504647053021598837857998139073190502471083,2613538739745701888620100975307372582278572,2504647053021479995614964612329748568610221,2765985240126282343222758769305511493244334,2177975976558241685163848217865582537086383,2482868979834837340332711934087987131061680,3005542694857550739783865175578043629311409,329669314657878821866795643338291025330,2700651025677343301486909396623889470461363,2700651025677343308737807983165050343265716,2700649695394632506616665006782822310352309,168831104307700759727837183830066075062,20339662688789892706608560403651819071921722807,12132988410529487845262913324741374078703900088,92815524346369336078631532366491218702825454736825,372204448045827342873087135775726114234,20518068653036350403342620899556578395517490619,305743048296184749267478847767724823996,2700651025677343301484253065477275295028669,20874880581530969192375888160014744362070447550,307072276311779123620624001679806043583,2504647052047993665326513511359815847646656,2504647051642345467208851004781336669328833,1272183841772332195036646398745887882249695289961485762,17841979203953043300746317296931891835472057795,1439800540796144672116773785118637624886738114880869828,337644520363411592435929861687341356485,2482868979834847229344587045245426023536070,249914984625687902164601490783215588808,20339662682807798788390931156865617034171651529,28558900523675365833977211120031181,11182440457154461119136981285411326733108397118503178573266,303082807343622610384487175481714808275,36348613582981044305644446177334740,216858674224163124880651347222135753632797131287470701898642140086412048635731459328218581,276497598014420332608055647049714865622,24989711416489013764852949767591384,75439314393,281815159004974887521045105129060308443,28558900509164714133691719457183196,180786691213895330036846605238414874078,1481004571746467187767210688394810408146400,36997413005813602061590875504645601,2989209139297758976014133134364515963901410,2700649695394573055267944451334757364930019,3288119873500074831258585699813,4974528168066346105508582832224050673716434120345226170898761640056300,36997412991305459100454209546622446,30830530399284353119661683441014255,3169272794910591327533938546161,249914984625687904230979148989682456050,33752148201164298551842643976754676,66696020751470984332238641286424865389959195665997090630243829,11770948685170664500275089177184995952641453343341925504503,303082807224774321836418643356385809912,30830530399284353119635293014463993,40242687687381390649757184340432379,4912451969686127687807693788669,36997412993723310739679069849523711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3900579367196192456337196692340541008300259629211951379796999582616236048823007945936013634187801889974655707651488331437802819910810816267717192397281020261270754475853802319658964708739701047593580763856288212516519343710159928662146443393922825354000429096041665101929835300953063600923455326345057616432394654765026692306552826836468385787757525605717328402147678735193738417343814699576571787260698730385337041147456754427643726155447589188554891513964739477792078812433302319437271552961216145247864292894723950733837114948468707285294733150518321303572351140429719882315256100461404116828310093909077633098938365722332689859868083720413793737325720094127179668272788359373438960180983736887036317889857432776916132102062172396494771430960347614940752600723200377713416309805680687775947939850271685205132628808207542486290537428595486060579817623007827282373456477544171293645725323378387531582671250413604436284038680561233573714230477074732432042295938798120445800160854005163318018007466697102033269986031682447853707562105394402380963948263799685862626544929065624126737530785187773405232670081547081911678181774831344536196075865126225201158645069728130715836187171547589205941407698551200109934906527127041303957059570994333642904433288726918782813331877923549761393915776062481005324823599568508268948892387925433468832115971686780461652804138177432483250585607485332784557372360515168958354601386009776867064456540884583159701455431573642039035919841359572060155338001906851374100348206474417475939856332987487223085677696262866377031362999995175307293314243050224733218908160521067229554442677040127104431616276026483016257644022823603263720383114394777822032812103847102911705968983488658989983914130786589217333253181638625832391269492865686771328365846740114436245889536707383267133087086954870643676261061123225041634159104090262297752778704494807109653216416974236330697144410064507006656859858665458090161565858087510938024782740828250502984904616408600741150426602521463111715466683168313201378922703348337719995405124547051646186289937151114087707121097834720174922723687201329745503130164717193358332276772316079248161408348198191134538012597702107895459342035018985746650046047326417580554100867021398441678459713284822924178211109808323292581925916113527516866122306089537556103893813940775595969926653496995349263866877551741317801347850659239459637541754702368996673109834710764171138774755570577685482291940298576799284750877346609363102468858271569006579470496058634809737550510152341750813049269703996090266309743281092020513813841712109046675746275768681314616417533654147106306650022293765777010323167835889962047447910755413724370288322330713877336850117181230692228662200247396276188077721840109016388600894660833490339371816106313262209079091288848247615831648490289217778672640243438781922501542434971292849626893617709774881759118645038671931903450834707772017993515250965802776512628473114847791019939468685690818251438749519521807352781235934098061006097375835984531084041245179754364263467319862512993587995114095510542350300019145066852348492725312363622847326006768645175994240341647571290007056281281190466598002018096210854438659094277767811392527361532903709326055446317984359876318051200993190297742037920948504456191580209477448141046037095982348236585708187226246724266656569914070043130036138514253373473814085451650090996383541958277187144270903777051386317484366226853002437352797566224021879093174400737516127023606494123464962187464030056047600458878771715297161550785522359155224860615999486592097296215443927646596095792191512829490428274286779800450980016495665245594293524368916156244405490293599209556037930559292130303541759508801517782817878394608590921876778473879414056508689052545419997662624707537538941828725259244383808249426309888812719682768136157740404352209467187380395401610779945248583784716364701306154724338313496337533195653920155454648568904304372660747994818888202390153571691358399515392003565420296675870304904986986347620694026367156176523012794562841654614777294408917666825747314895242693656344821766217250143566109073771524981701216476638839421406695298411017773874404005946831889954384853493036531825743209773042423496247247315908435853)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [12489800319747866865701717853602446793802618369,249914984556356007737922104325761046018,29856974723799896546138862640338435,29856974723800044570458016686970372,36348465030176330060011458282919430,2482868979834936375534968149858537886193161,101209380362,23773977390204361848501414363639845734056498699,92811853903771274914251383053554159160579016803340005505504782,29856905399157844138796057965860367,26773998929515800940641452321510928,2069001871613459173593639282693170227156497,33752148195119669453769498103223826,5239113378660911505415688721939,32454083870705731396463146419361301,12489800319747866538857740121997263732889327126,1568476620091244281620021017147410024680866823320966679,25962722369331634455210688206870040,245256683492843125474923215834355013145,10142324025361441522929803233072668,2700651025677343301484400639429864971441693,17841979199965359313391569678220470654631024159,2700651025677343306323646143117093710992928,150883037255315317555635079811276477987,138253991913213185178547718289151759909,6228819238102832830536411898198665575206750208203872376358,3644646608061215570974169536047,168829806045311986642802978378218903088,20609265639590651898085404767032881,20609265654098647177176492921984562,20609265654097761733460954863506995,20609265654098647285262883978876468,1383075703790833864929293819167651246020149,20609265660144014235084579724990006,11770930725506500580128152530575954299558899595206905468471,168829806045304732054867622475435775544,20609434005480475819603176643237433,168832483491746767561028375376466155066,168832483372904524527501631934532294203,1383070388177113129760088720085810015508028,20609265654098499603223903245571645,168831509886574236076400662001811330622,168831104238376118413894083522633012799,175391526543324977234647383016854842881073394095680,2613538739745424582797893724418202455643714,39025871835158922066182000131118661,168831104238376111624879770450149119559,3733729920869101309270247446088,298432294398601917043420621467550094927,309730732372679643819076816140112959057,168830211743020449517901954486183040595,446097317110909466358945365,1383053771122908542917751762244712368838231,304680891188065929563772505,93547434945351216968610048188526057550922482751069,11330047279750124542545110064304807211750037086,5546274849882225553863759468127,2765985240126282333549581198856612412266080,1436881192167633232044825583379904459421297737021527654,1383064405920777163255546728292791073805929,203160057685282563624062995667287607860198306616938,2515536087546094590372887607136021404587627,25151990495518135063633940775212652,249914984625692740376979460877095573103,249914984625687902164637499789562123888,6277862087469545183339237777489789241816570419417208100508,2357312293725581489278889858733,34400878286054996354726196572100291,5068976845077035566169424080637255342630753818752955314784522795488971,40288013329350044784333,229802316350954795915452703783952218999596342899745197197913473161838453102290,91601697279134055162853335837140792540273570622253302885553876,96427464509346160193314179773642374665712697768545940126734040,789934999368088663666726199454578083642213519507212483054658655963,96427612227549885701504663019357606892751314117168554337113820,249914984625692740376979460877364008669,51428246220553072528038423315570056707837980212895618738591456,6277862081623538661238221543617764566868678423473869461219,1676260545256896955171206365308537044519960671220569829,11419364603395549551589729992085081417213810408,38944762012252443229196140943808233,16816144928141757048863396921235450420611094254,1344019569313517195088823747138450580733121547539322660,168832077734516828084224708314531665702,168832078041632344037084938797818091315,175756901930863677824245658732341907297751578974030,1727532842119724182113343948843775364621646287266482522220130594081821562377269200403995826025,51025972169283349220040763596984469075833296149652184128034675,6277862081623538699355164118920909945260409887417079961507,51026487189557112049638484915069119341079708033113030949214120,5068930765726832888701217637545299469846405477783405881932387997194194,70000501402090429605523648608936721930493619296732537074745949444502569503549855180400887482013554673,312791155722736112264783191198020450001374948119226445919465861868356819735994694691326309140319885444696633455515637,8478143845414488113364993617052754876443300260479633553428867750848698518814196206760930112182271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 34579109513389299615707022954258340113018040870264937402770783713315363504136242858611747359646917800768133386227756562829917595135263799435927628106725766080125244876666493068938735048646975755846783185309392308096858203026032806349290749595281362961887098223358378025917222710930943009360705808906119672212078432849566841299387872127715790355965628443176651487586482288766507716322182974784313533035890234511878166559969270096843024269802512482920890639071531524341428983423801976173103972880102259215375292180199458366450400849863610590924237725468117167646846055891977906605493214420554717678292811764633948342777035236979850958459668630509199382069657507335862802224860752227310137683821912658141688749135804393051957897557974741784240397009168321406556866238725010087966050902942625169349928483254901790951355040221591770685533376773222788301212401054245155504866257036601003267515075098628911767597113404398274081097348227217546433333796057126780297892969502676778163475239162846194207159095270069123155909255962127643542600778600855833641438368959334478442022168535761988096281979960168005373263556702936084467736326212518194079030409824270185768683819250334542602712968719108607869070066973595963762071334359872060649197502752492792555511188433434291486787163344376543153682669534362193826683415741044867950969395760717528702717172645507122716126771807010012407051790992391505926484068324417283717558495557912358865367680620468385341965169901904963009442890231715220333716973116500642464130824308392645335073096672120735079962593031972597000682503222158222048675053651944245268732885524964813096945294079973994100707169335749595629353720087044063087109491713586842778912049534634241590003457066494474189555990025684943610157228962707797386022565853352000522876592542620983408355646282831064701518645222384551841613034070349268677911689765478302310476174356657192644168048172957538683493825150214512704470607615192373758902358563520696409823744217692246221815870035689969161120335878425673986552428304601407625757495737431397860066503279672824356453992692462565106316054374563047868662005518918260628971835517412275584956258250173432672128903642944532709645185087114791307472430358080068564152187786476235643853267495886375342742351214445065259919118495451888205783135200970886052950785412404118299452142473951656826884874370977922815760023686836923003986777327756084427838613012290120671205852029807823098976240087025428999718960834520288844463446272266708652130353154179120937947025052892395911931934591202473403540140286469354919913046593159588464411149426646710577179982608506955040321269016093032180245379579667592313806738263686685763749529382313439653522424903178813221862158345742873491257277356616604645375427593996057603998830133469698286558826879508614111812581971709336287981450786728961791741016601742107765832501670348736286734927594142801195356313143797921442122067912395005157402183395262070982821815899219147621940087139693683899934984052560934941317287412025438312972494110775886049430314087376225326417809461325688934213564397983482691939100496940034601839585564424146760554924966056571517715635115009704127742579753639602779252164754369745734542535308260883776370432954396335880664667915923246838)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1383058424394796122671637311369066266925061,13756440321049165427664894078783848797467043020097614780463,137757858924648918452672832593042079473858636781619,38483182620874309339162785013654191481598666849917623306286117322905643986299228689936667017099795869957911320661,11419364616688397347538413493722513543646287965,1393965405687933247717782063706294398097503,170161792686515289028049539732460673121,12187164890491097009832859971322674596899245401826327271530,110282352043642258952896426001575393310186820512911999942006973,13437687242899096586150344837741825857033139201123351992513,281815159430835933474880638420690147532,18824324472458768444223765541558487,168830211743020448927462028939401533689,112692759110034763183430806311465660124659391993908083299719421,6277862087469857486332815264949829544617090330491983665406,3763604910482614933174003079430,186112527843532962585993213375943022855,28477394470477356009708587325921544,11419364614029941524348978829660056709243476235,2613538739745424582797893850521191045273889,2700651025677343301483367621761737236551976,4660951431434461274127849808706789189359301915082786869478286300700434008777820192683896553746023620500625705,1043088754071336861650164322827560700540267847482854560437069752839381645177356106386638117191,3733735970368301969457898133833,1383072380638922391923341421074865231534411,2482848375502759127606629823306348332587340,38944762012251705233330202360158541,34482612083940947891217815843051868,6277862087469545183339242158500171987775697355193560373603,12489800319747866538884340917661756007958223297,11330128945524100224771201301940073009745795527,21156353386435635857418057498440423098545742192907344462939669909438160039338393346883866794067504680605131855210469717547464,2613538739745424575543158088905566336719305,72151925796941501508868746057398525726206110064796261181563211555000362160546550831365370352672508358154531215864,3564927264207556626020141083183835623284796946304336120176510180637335350392855039]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 35994965950258995736864632666633154647590875754010680468754910027668704394411615869793746000516212496324847161829995681774910664939141199499860585701086135951177167839503445128640069888303892231458277021859068557957844525799806381527179215785797644996790257475421948299248207283611701263418387909192430014636218603573874276484093775478663484348911788105266243796561167086046914385690725960407382652757748700515560499499681063982190397506821183723775313888630636675797792981511242236469485900519855854463681008498260238516792472449754732444497393118983373277527894228595860845876020723282197607548655317467590264460320248332442259814148597508754063449367331506114978277377187334529194181410462882999457891590684058603214882534135146425286774341638670027108181329172966095153216651004401496452639735496037844518047122556592083221387196414877731396022234391889401800048628752054064014776351909761190420529570460498048866714507742733828978983211996418805336288994876409158206496313887863983218901727267610497206740564933850557520041354778174101454178282541531151750909576646951230286328914277931932307670019252347729156779662364062680952442745979052953567879308655012850377809723669128269660811548226270918169111943209265964843903900378950834492596772049731496904066744080411254993901272030078275257566610048624906810455999362476336210950994742295194503784784267048118988562363694780398154546936576265711885973957966390005685703963262637951788094803051818265844901703553563041266717499326167887980821774557429703057382760037179192908131225458219457064161987699215786583914967586409511936997443115052529494378453386788125592226044559997953171866333897801462793767236809035234066445401322558327930427682287971057635932158906550674277089090326268030274154366998299308303186028645639462447214277301705203708464627160010165978286863323553608909259820941275924580467800448683620168669525813298693278080512734733194672134852435375141857156429131213088737625716426893586771009390490233217367158158127814993946302847047690355901040525072076354265664128578800482457067080586846117259871616939792129816045176870163235002112734564314172166101579895558236696770488394395373424516825676048313230401862041083216886480944742850223718442794238275394408068869768272716964496096887148226302872300406222398789449323225996269642373017239570939815234403436909858749515880112333422654684038752166949432577662364445193388870487699400463181771290094703623610407898914078057931511050314244814636418658699890882246795135847230540483537790665884798369728865580336313185842890479906143568941418383167680740197302248121658798032304459614560289455453849529984864687432502263178199478190396589452893059520025251854703346216877582837976725772385102380113208674417745087753629363294051691773566919792108721674975808992686541967806955384782607505422580593340526681223415142655429952087297732514206613996794575672444512072283280161030349723999764451315259965814649784772495897032804273708)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [92816416365291565849407489542974307650163555473980,319035490691580148381606974190956976701,38944762012252443265240331392653978,38944454997077333360948881503820443,96427464503351810915525711137601238602163823171663254672284319,186112527843532957568442796535563459233,5068976845077035566169424080637255342630724085218142248354870280624864,2439312838572461718459356925024778622868194,568963797782527011001934791101902314608609281013299202898846907349763385013242561089725393912123386600163,110890495379967857867457125954877610807731168657586941023623913,3060325610301572770359120304875,7549206366995291473063606763858269086271995043465471864177968505330412,1897367392932921912062669967033055023444316267212924188403199905281265879955708658,12971802582564978931135373705636804129161388367389802109686,2198832996892690588942999853817,186112527843532957272772423213578984188,168830211743020448927570115330458426110,15421653818357602505629529656697971275582185155112546661148520515459922689569766775614,18824324433768419273541641257098078,25742245365280224333318918211772658549624475999003365323907336495045140375366310042472,45600675622578395650977,2308629783948037367038113050142697527188438,1825310570258833842283045436942729020700116923321509257328694861775689316110325729959699815406,1383057094192898005207434021762363069701104,37021696637401602232264026257991587845052162177285552370170058098181827314454944073418260094372351033468399843724332208593905,39666102083164614922370322388836014108665182035507628942299123118989378055470638049079948874686695956328835604015781580938239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 30685407213912171544914273594759983138679753997957730014503029710606771763938459328755932253288548888141341694351524523043006122325383457573170341986237662558036067928955888515214785942148136216184090262389678072015395784719672121300043204543920918415539007345310865305729909232219726163865726483871461549278631718342171030634341201915910769923198646100778834925714173711057823445272124137614736724347007850965652112562219584607526629417841064524640200633243784943387128342448883742623415389346481919460182979440227297726699261630893778954639929436853544614573497407033102686580408048143218071815273833695467637192599250517454434508860917307978622605311069347299514007004123773505863029924215242184322136300496744629404413864982726111050486682352819554020793291663724278847329689407624301697188541339038369970877530929457986645413662847234035368243288429614372289019363486849711857418984588144491525423633601366229479579008454939165095757725975207447955126672694346704182989768179230371380000294387776725387623817935570920128593254321533828489672133089298894978138454546058691456397758344343050465219967431789872254720710643372229829039103299150180825928974783764733321754834157018558397839566017428225907680755915844701156321986223332219454459661906165041944823872410907875476112282230907554111807916426397922293571121823505203889144472169131158916945050288034518486702928792982470769621315515855457089323000488965558456829747769173194696619516557885570635842002481843740842580542991850035792933730268968082739721648192539219308720225703747236501000915318778511452966829084476766065619812873387243695188240664695905397568887486082037043161466200253165875303566357822533827028450624625064567895677351951243376892963881218901130830786470439126039834169872598433631715612572616426988115518538078747513772752585209561021117786505970911117332062191912444811064377083393256432284868928585269408926735296774673507692746144575988463385566891826641387483547976454368807575925794024830551961672289210913763256992747235552038587832012917530161722878915293127483111285946024093060505934171867266186361142434931155607725830406568530563803094663498609377311155171531906652869923586241549750249293468093474887617685160766892461178568931456217427297594649851471411224649810098433959273646215389101328121789053576219280939369751200788294509166789986820669406917158238863663941711619712012235453363913509782303237803068749435140936537121453954676360878181145683425365125355287571096173636365914370666047462635527322160900388402777663003976033399990045054249221798762031945066809562494547551737461585538547373489453683276907019970551972950500720504042247254941411763414913109905294054112899779232810240166224167259234659515864756046579984930515766164653744095565172661676229172759290942238047254697895216341158601182495205069843177030959453575282366235150580916376250237502082986804980)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281815159173334733749390673818695244893,229802316445314609049612687529623538143651084720949664758390568939004800015463,883692196341553593030756270735948007710040201649950307646481472676,2515536087546124300933830456262618983570624,3424268697497978012088759436847088353317048033112009050771296800414936,134831242885678234715287371766528706132179909975337,4660951431434461404503623396119682314602774754780456350530477417774067510808663887802199758067489301021695283,42188184505795003966374198772866356,1383075042016412842805326758463970214714677,30507200271690417744706725779119414,37970849813664483375029323817426232,4753999269073784573876480515385,760352080857161840901352550136128278399302601653394750,51025996722137077692230775371896740631859685837239370919615878,2983764625646537625490406682335682154569149,69453588596499879272697118054431434888746250123693750353863147869844163209621917480779920195205569984,760346967831805200928658640661735120182241346591497665,158584257746688027368966425207458753058250743848386,12163225700840544483585937144381714395999400986199918386628,40242806535670381890522439967317446,890305549862976869594637485924216570749781888318380214523604377031,166622516702999359405254606136240608762733174988233,168822179037201213796989724276812684746,167499928071442651478546424434592325068,14318461426027377626584327370037616957194345940,107677697782156332955455546982673157297491663838976164132888022,204715715834702797636837746145348459991,11329900246524833540205588091759230184787058138,168828669596456981829368571593855606236,37484121499568750956658012177538525,47371563053654512606686,3773350051625434138254670110176,3179279078495198955583523266019,1382930588950547337138630374116422007619511961722985960,350926332983410195683655685715863608810,29856945022911246148011396324302315,1481004574261951502112378699079318522699244,10691449236759135424749572646024724539004766243684795981293,11330014615965239826388342536995014070739836399,155295879008241008694628792068308775726702768954867,2765985240126282320247707690062404995390964,310731423766882330552966645,26045070155260272792590047609921015,168826073289571400750814541487950700025,3424301612812163535502388789992385254108296807989143373812987697962491,1383072380801181668751964182369528434105853,773480752310831230620966184688222459348523236292515782844499041791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1284495205160944404419699256253940467326805718129651401401748372332249772491522450039056185816917510229346306387645419858377712830452631903976385635179699460029280449307241191588570410861352978595517535783606573598644326838801363647376690777984562111495978596768403585817256046214170779496355431562630384364064351132729061478378335873467716941273898539964757959155001226422763250958280675530669241350501231044122035758701377451289481692854910224573931834302423346426338201198655528856989476683605922991399443024252728340730135106500215012539389729845507623800553961650265211487373766251133821921944442307548719538405927495638845271976309220124283039313495099791210903727604195335776884424105296039713815917145791594597150641213947362580862684920205304771165191098972598788216520222937941974683648411675886411311971485370498760990309730447066909671396605004736762766860620795056471460105525914855658761369176498107744038525952525378846821480524338792785801257944227449322157168713132618615969561566102793432851687493719222950122831630794835242854498730632563114048241763416317171129133186096987882039541450794549960690666544195625287168603027761503745043997940211941325332827460905296651872772976824734341339268642605278454355285918631536472620089904132195171005442901724984799256398106214216416258697196783976924663985275762463183358003406813666179898636119851196782824315824838223934749168135292349502832764360381925883879144346542676996608222939031066417849232484024550382301728593985725181846006815465533364623017428334348927856245772623936674703055062001987505763407059991750886800147041218887870033792024636371286326867061958359651672992746678523633456070014619217970388613854236855281064264488695672015545133870689383507445041325923913657366598323650634681564333062879593906257281399418087746830094911982029435648802672489506833698739880466326174038329850587682327540088423117107757481915931445699286550705483621372542620971193357018298415945559647765712533200766668398724110798508501248071839490856059546667244964568179613337406014431423786562316625659319077690795687314984418285669147298168957691730074521734158305896010724356201239066261339106340232960752579665944241496250570641543638358032210592718519234834155475860927392694037243751172024377163325431561682918380730897132323566238617887562175626061329737745326222675988942425741249774476549926012905310027568404125910221183667800975290542012844111562231861563320155653151890818867366046613228964189365262591985893909331574842233874543057104856037836314465803517174100628778119681021543632580277143018840887148187024070095097692404410664643216614023261182094259758038430462741992476149798111871231090294829782524658006175143760366959355023371736677500082730894713744585422038533695382959555183305714614578412367154722738548889804235690858257913531170935950562040283992585589315820229720736692341809166516627180564998005784829550201142713404663877694066385691967337902191108152634979446017686779129097856539033774139982217765)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28534831889713299494594805533615678391059816077689384335253300190814459252996148239874,26470746201676222489303982715337934575557445716519806881439849336385921379258926243332,29857747258833801269723975709629957,11206367727893339629728934024782374753935365949577947913740,348932491296809660466281005539713424910,418006773075691281919661689025478715301753606619205603920026410511,11770326097528855023629292248866098783108175289515707342361,20608195960251656454001572108049946,20608968437255940721986828655664667,168826560067401887800608888268405087773,1383072380802013566876953773193023480110623,789893213314714669683332142723979490403703909256082451873498832428,20608918974062377716111806485241393,25962682755250377268998695906450994,20122190606767415188096556566322740,372204204637103851564925903613233831478,1132574708316795968929658889488231364566584,5278692396346439946563261832761,25962722379003040868005932969008698,11330128938210019080995412984115029995346763329,134831242885678234715287371766528832235170915524165,517868495569227777726363206651879460405241404406734419,11062438324736196060145070050158112627653123673,51428246220550514320217582858998712696394037063646842064772767,4660951431434661661452300383884148516819576793826419493847296313575189878162483497195617952005710976297049830,170161792686515288585255624369393508072,3451291181373438437715343764920515256025956384938898820932605728825108,388068877769407265973051174,383589347423495579231265208507821873635840587338374909213810070469898803617584,85374812357629371540450716155818216382104866975384038810066738,1383023196039002638779353833575171658620804,38182514126311107825726276431826667394130509472517312619908691810521135589672152625282211071070075858292358356877,249914984556359634810979283732172382095,2613538739745424577960862154107467682160547,6277862087469545215993721149042837668294481954848467885990,14318461467240423288598761991683416426450886576,25962722369331634437189689137471435,591068576128544786102252747259854107068518846874934971026384582491411141061604208326302833054354802598021275284774862,2700651025677343293020886830407341392142287,310731423478434250561691600,127827493529709147365035014924027012635255420089198085140086635708025622048817701311782891,164843743828624522414027886624747855852,938660316009360850827574969652851942414664107535212061083327508870342525427798090601689601482370533560323831311554070349762382216991975685775444094018134015]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 734311942476437464896160460987464254362514582289204848696758313557531867195527600648478662357874784378606448006886691091386940125128603759682737346565609353184115624654031884007343680205554632453398040703814384168224552125201385199334099800044413848496005961112367881767521178318578966503049353668765216433482318282910497531219785304429203733874157047732140678021401090734636157719067488952199399160339478183728397767633448297325429923896053571251837053738403770451588893712693191188936570374216098202869772666977975102084815391164549225167140669155956437714102367062287435557208710993316197212560537615672151364266868965011281469051871126155433364089425475984797424895386121973483959265749287848653981893333103049110219509853901598761107282292292906310863326172765783369484486667362789163457994502054593005165494893453700649509494247414879836628948409461941020982997288111117481639817952566906139484111649885261535545703720707012910719488504175565825491346464727293607605688698864513188355821368002015530947446774749798978242634661070444838953962892189228178460756749570520115459374829312031136218595402549523114500057515484113553998775269087329513150144532276338427876142478435563663967144827015818100340787217844098034400867632314040369219660836648998488782014099492616656759030406847533330804743616316053750524289382640252223279711211206118957810039563871535813885580440528222913506229145912658042614324948309062644865580362235406197874034166045359313261036925517451711700839754323885726353002849925436390322692403834963455434961504029090203421261458756939307450250196886465081011333348131701230674750614738201715541233113156848816905968310540646845006628128777802089408486547502074973833890446516223891148685987487013545730265480880078649614166670880500074374839020751598563667901446426355659893408369254255271930573433073868554239056478577677862794704562554736130652327563219904249522931263521872328862185650869333429506154661176182164619293936777047589555061365748795001436125509168844001135747422706995934668866847481114619239727802967475152914946741377316976552179061622505681893737350249813294843367054738861676104537383623511533309211080166194165056779438394486766543574983002992112382785832341435203170677709215895439399420864060436536915113285321656113701823969108883357494781385367964940077702258502997089486769869402265685591225618386306870547265038885021280363634476686785598736891535279119531729928608968073189596492959095858298200838834477647743923605240259786670138847297474434722659001406647590010856383058411628623220503684974237529847965360571327698968828629968686359835830043511873207135207975545656815035061678187564015909112177191757791895777892957317132810001640960393132818489586487188752003814948211522341640192168124453353757326050279074031969172815986484923247042209276462913090308044621092467547711447323020615694443880607896778223429883232239234626584992522030600929607558930120520379866691204607369377732904073)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [269853891875130589429796371256240447531,307101546534334974142193713,11240697265729088385530793521557145443867041844,3424321357058531114795403547725765497368752027487690518747316751442013,11329900246523373137373765608011130467901251697,170161792617161632165603577874849603703,1350395304205266921528563585735653583528059,1897367392380539553276870673331988107952959311128572917675582126990944389126692996,170161792686515288584823278805165940879,307093281888534017439441040,25962682755250377268992095346794650,141578684861917543494212716291667534038,1075146929833942520948787801496266245055431171870539796744620458093675520868800366315118857826219612807385,7131434151448769616774909686086321140593686820747928125041813917638876,13045727560881768275969815133385986162723694757184938254578,716788317998319816124922180847052346323722952891695659880426237440232626883322678352129156699668353229062,20609424068099169459867280653426983,1303830852347600786264336644433102605673456299893909274889346066456545494446900657624121975169,28052040538924140763792668111387036235582798572602203420214580519307944362,87498507200351043191480577245086192536443908680852566588554031045551735513449864072325558188561015253,117293223237729331958773604885836222712803345146345,8807603649199657131612469669842583549998621572299359382207669668766655467397497940943005802385459507311518194,8807603649199657131612469669842583549998621572299359063433630294698715488702201093993760203701501511187145203,29141930750778868945255843346484141836985263638496554599380105713577470303306271695356,127330170293300265127397347384006731990385673118355292901752904795538111814957135160680959]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31402469269630661867312064096971006458232393859908314207306511158338000615024785117908133969212427949390848450295767420686153834544320726784978329906288704318839817237074247423759320290469840305362687450561261180930407893877069091015593703911438615900171600607731709609754583276940804914244662375002091646345060767432181479527276229747341694384022782423691708084718967791837023505175301418839758252309700488109189014220262621326617853865658269174194893949746902470414683496041710718936549826737804105841257829272368824344045399987936063301339757054244458797204984979633333809390645052024734715182333303441109482374569837537152956411814198323430904900451080642587932571867209582455744161795631717422926764821748666347709342581576092521121374340409689393262706112957864488034093683342391951619412654467067675498698695867661194250381206045258679414623870608462412392978744102294341275248260030108768495887830770281254082822125018877132340166061345492629059488754397507963575826974355815058692388369082858671912078144564937533090039966753245519145098316891209346179683103901210969538535966553652823896061505455141901808059408254303589437672195706386510649747770736131675704796228818222718287604220953450788567507708892971472625628365247822875068045155286799618131690557511288024716243250472220213879875011069117797477318543353685122781238981894416946832727391191593442675392749503242791695060353637145541308495320427952464993029141490302439219155192302205914887728079838851647814689575632790543294587450809451288138943062065631098880729023283282824919543153179449475535574907528883852885639390443552670015422036714267516383387552515980878209413931024635642714113604410868715405297590495142857365276248770509096640933553828674038754651095088141913620799125028499820144201125886884400532398574127389690686952162291446114918583862793503957083186826007302089678586542572080205483417378300149479533920138624281793684476425535253573318028097919041490108007292523682903096938022276450768618018448368874365445455567647746710794354931402421992930685360547078173541816731757245185590968829273616174483561074278231236475468694599437610145148093687347590237703983353643830302849135085867808862966842082391156867066678631839190472416451830904315063617821964607152638299850754484894969062430750025770018926100688901342672892563760857205516011763448983453758840353173662078930465017293933488695132296006360097667864574693081975209078018598066285304273750815237375481488511554829358337798350956390563380549185662693737108552723768463871890497657541427380591782954591765120697505753484591891175040302964980263251987066261996518226396570016844018597208799275070689709314836645906061609632835568224607982062386430452176436049583403797349748904130843974007773961515862870915707565919092875094474559421610740210419546332668145321495100036372717029330348005252168259623650997809608800066046796145320875066690959311800)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8478221264221176906189797558928986486971585350625936408179274990136094713330799035626685464683159,39025871806137618413308248242201354,117294695244824059023558765582905348122254715757451,2308629781919707270153823796044928323429274,69453588596499881215543892260184350054924740039088380928866808248924352783310317543009008512856597484,8807603649199657131612470034233812164908492968109784315403876252714172752857142580229321378081378873961980927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 29678312537399477257949441629245609788883662097786913566412141726844136999378484814474584668611577297906456794131543566904880768308341798532736243051743297479687118268143093548000781032010395891935481384076952403117925201610673739285126964080806050973236092828017914709077860968289197145862965773674369937704782225257837781488329901452284314905267565812187149205257752213279305467213288965785850239465629041892915537633312727010995809035574974419806978822450667273149138512500087317085324774764255191309748998218512084848976620315075664025835705564525119477687679646541276864895715317053110267409703365881032707659601680473155182312512044260240262353974982265574108716447404706673922478745157919589952359994925865017368872470124407347529298549318864604680261566311777950024391589765183612846504008116223626436215678495217896584124622853529475922956427668576149465717554325401728304123750657614553752756866426653407725646174247398812279940899757128776437174545607103221439556410835560423102249105057850741847288146242546487929637139559025106855629656862489244129185300858971694351595122069590439836100588429811259531622228211043236803790963746196437098362274304877205101283214726237656131483606278625700670101988306620468105024079547726861752466300725705190064277145509085241286101790762432515611456572835818654612219189262110582403954122921509818032731824248503780274222194268922368863207225139878946454795825912693078989282679995648722258664945523378564434831427036893577700310574770047137572061648636487942707179749237082579733023016540871037162100553179045406125249626315894556714880826588601304612452824575270876002024737900261800520755360388398979780346688760404755678660118476253549624649450533481820291729869449928890930324856186505554730668723322042241688229655245615939062696331132472344313944074640698531261060062729029826892801471823199677759969380716489450481900443062034229192681862441713094904229855803288747360810205192278339297594401965426266586311791612466548403393313832126366561727538064222728297268224525555624487525133668792863906533819686963802897202464869108200852069094037392370187955049365077295185198050402246184396497859201762750530077641019791999273731426909057568929004853065689180919813651505481048853518776997007560286315652250891463159629122215619862223087020745090732803585743123332894657888898264290169139402784889352222497181958292405044973077742360066842269020001232926507982336267120553639915621156004095722737977397692589024318720027894718976792937814868949741920021736259061523624557504669801604804071552111021319214952902270634199476682052611717297778996469109562210435507904161216394226116309886023802080930393994870623864334739503411033299095382315004475702038040377631468368891023350346702009741603710335701842725895031336206888310775882986816264713831961944407473486286007175009832949490781763612175019084917099680436739585345548)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [168830779452394766372252842492775638024,303082807254493345260005144928639525897,1034939119167624134056371772330198545625770043309038416692909055046761472630003406998643778571,1524633828094221988400683407238133163762701,20608968437255940433721263836374031,310731423982984743922181138,353584464723875827563219733036420637720,307095494705147545383904282,170161792775660274763483676440495334489,180786690877116401986188172019386983515,137757234721595313960210583642256963628103014851708,35421207493800379327619,9024147946091566040087064129946553873002416755017502991523,9024147946090807727622075473780297745745379743803032249521,168830779591068229583827666644372956352,212690515951475500046591039888205817025,167498305478698542584103664857034171673,2703769857682865580741826782491,4314006168646113750109254674456459532926757142405150307433342205797679,2047303553647987116970919922762697859147135,4660951431434461351544666597314322364760429914121798729913102832647352898297495539677249086174519838394918279,51026462669634306120113310698068536734556537723143544806155661,4660951431434461306720425430058566569654432929632837446301788637748272813433973131259572898756159497914393998,3486190284213278529707221984655,148889113616948763062030858734615405971,1034939119167624112343256788117642739692466190943761537235863430181977757304583924503808157077,46824871511657175199129053772927474809062571696578968409888918019492816291,168831104238361604515044394900052649380,38182532481025011572733936207481965824014455388218932177158889383918398724742943709742581444460240247903829992871,2700649696368217878152888342503662612260266,1034939119167624112343256788117642739692466190943761537235863430181977757304583924503808157099,38182550829013939960659123548426729729187381167689662684871803552677293683212799569198300060188570094028495889853,760349159013525924102196562975778143501106815659713987,4526201378212145744371182020043,38182550829013939693660744058312969429809667896495648359533738258095697439832598591420834337608501341158235022846,35339273516915896381042405276651707055954690717075483810867512978385774079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 26149865309412635304579343530725671896178551141627490730763228222349377402494588518163488700507066378250161638648227886947890439594243507625782646994503074704389533362224035884133761868866019800748114207776562979269241016362334219507828956800521576251972567064166565204685333510725950609484733912695072355653772237794273992272207275169519229454329916498008465071939565587599855448168741348897414002878803700992592523682398668784426467331950552120834336284286149006225969532015307330588121520959391443602658509442146682240457607589864013671783100259570679020169567282317666643275571267889944384478540934252978757421541669268126383320126577388067721793039284222094346847049813375612880614399793718518534908220005329373888690322502405443095113313047400588573213833557239078488760064457462542376955523965574554527843236777277545341359181715546172986803980428460826406613238143349131294062185870279226351275383759701002404580054837343213255821066668682423061004043219748233956120991916597481069416432653000764734097919782612262800563428282578269591276811921790316515417864850928578683746593718538539865068558014010100001543902232052960244470119107480960431884105339361846556623823106786974128894950869817551011473913425595868771384852915991041961037864758072496351176968041621397179149055518672443619029445567026201975125963361129752609150928956457016156215625814698637922240691343874782669225528507021038194944428792026972180027255277607470621695356836497279611678346849433228328389739046289908733398453171627651234917539135826992448872562550042536387555736543791237892245088243075764403203481840814774581719224552930870541179661504746461951154696515424143451103197603697169396414928529787683671872946453883949986950950553259605673381962809916804939404180885401700446879962216114820305144184490911894740625988011091689386122531040375126899754606770804224584098968172576732343454617250029419860319211001198930660894108931177770726071019087630338853274797368346551718949030093460633152670158735531493787209792836076606465472612264361043439274861660501711241874918785880776966012225837152512464365093450500254421449173087540672595212692188827708903060715413577155815805132345974290051791428471250517091683333806207313168417710660004067918619354130283160816551680281689807108777098474238250977402004202335061994350315940882343346169499825399948855167732393505137775276445899509400674565542356232072138087901311006100871062397782826811883952203836615366801195115380822279238400837369677476123968706284058789998688519994675334454165317691329874881260842430343280122661235672052735541821871958413850127955461065916933648818266670246633804487403460901031182860486752041054217849560279433132019272509794288286266986139135532897511847277546633262507857411563223302779307259536726017740715382360801730339889524792124524778000869520777299588948086620682383299639048828453953252696472318595767069568881799314000670369252040691360036454781246918678180791287844785)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660955911744865660803958022493940291368801705989180579762577382953445195396750421177866584718901292929492573,426767639664309891006309984,890309567208051599206711820882027543920952344981264628362879706722,1159820562973945911116743066652889692382820,4660908870542359553174792970656847760489902159247472245867499600205995245321562377048619928305679035674273392,311057201703253636266724231931830609524,20874880558931821624253188282004212248398407285,28558900489820572764192549737375350,175074292969081802943317313614310501535167322331046886790750813019869447293218926580835973,2783179368958860153447034431113,4660951431434928659819853586429428863812025155928212903071420160418866332733420130873702594194938546853357285,24309195315516230671158596702061587621690615527,271074010468799044057858719872825564032581247563992991198872771013942655638647121562052328,4660951431434461306720425430058566569654432929632837446301788637748332703130551216429142452687067489119610610,22828434707693764548492363437030204856789516718954130536713401445260317203131543955194,11062291272239128033397775169323985467582490378,460617562613519507898083085,3268295909090913988742438037278,373574903601266207319238432,138253748573827632040485981406441776929,3169277632975053034082530240290,329669152269845343660619731597900785444,3486190284213278512100539934502,30830530399284352705286530546444071,2069001871613459173593639282677774916888360,30507200263227051725820569107212073,4753999269073694484289868015402,4753999269073784573876213425963,2482868978455613672989328841311110247491372,281815159173333524528423154010167715629,16458891953818143886143477998843851591206938414,25962722379003040994113323095041840,141578684861917544822378289598755252018,1484768762309636777781486467820033495605395628194277173,1101580559825538052688241634982946502166177450197296951,5738351814048855271098763283863948781510223906521364047672,307089591692989752648967994,581530805432814117352056635,2060145019191591904061881329468,2060145019929749903983484872509,92816550196992658357762614923343839204789440161598,11330128950841255487887385156486924426759677759,166987891910870963778032852543124405581193167644480,134470283181839674740574602659010215273245878822721,87588520700018228645897998331171190035591585080974305145956162,4660951431434461306725399208827940387075226328882157799219894066639579254845441478088822055907999501980379018,4660951431434461306720425430058566569654432929632837446301788638328168411845959623155317369757081613149251582,2047306222245767805999335678532351250114559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3355530873839502140504563317370864071794191425070608471953113882410359754576939814669845690311868107459738946798955957909901484417253394260831916169373169789981796602313865486849610044698257971547691016445854840545809040280779000832369533646007802592430103161047323607035964820809764407934825741828731445344985103259139463696074066099759445129906906965729851929828950569264629676184166812001801582187281246152956772490986052576342828617540174190768835863381444518955870281353887218807789326967172395592893329982735015025905049354287768474232300612190054174630455984619984049652404852888734115233888807831753928904786247451648864696493373049392207372243396552771337304439838761705589507769996755294754656877035620906299644749858313265066651570825698049182175241281498832272625836573002959937815808916980664229501936991768979270274148994138503298614634536695352500627105753890938549385509151492930767254022967728619104329739088311250346956811177938875428223236332931901271243918910962325720014986640785993358203146056550258792572803331216829477197561801756460223624955875245969762366420003344827040068443325549940922285880261186263715309952081855829113480902681366120977980973556050615715179667685213612739546814822845080996494715883379263171580392468837031693346011133713216919754818965587878629325392941800611980685819974379222217872063301950705786731105776262535630777210333498177949352032148937021941583439555387092157763103469305330521074293324375153524009421543825166723896579533768263208066241499101805589463699613920694159552885522413662727249258164595284624177761140811241968765919503565231839391449679306257045615854166280555646271591001785653308652690552039350764379598594671398532171596435294745883754473367496292088911837727492466886853855999826010877621842135603790281502446872390625098938772009591837816492986363214691668916392127548496771711715949537363894204705060291408652317365067556324632295186287702128511545082696718808031748041768396642749738931537256737853097731930453928221580556671671040938110007952591480879292680912358963561294277284941673275719318108901120033929080257557611418809934704813688946079941431205531022136996508525544716123024466516066991814794810375301537849363495977121304666064637953148596051783139498343640371631364725230870444841842027371165408907460600735888733081814324804749259892996833205522369933772955659796990758534829389164023536246988594091155767001325493912251118147913449087121126794563387673695645399390547116411545760089679767352284582639593751177337441966599708300910187950242265522386936092778329417514926406404514431689577904187975632363233310112027425402910660041790830076389930662442167162520348325003897957008988612311988699984425518774811515191739887219855940525857827456852672053449002942449007996005666360716462971669395019547845600597996461435825225524256523537303566563281108461637521987024733996353719173708446783069813933689841034715819954926977903879261880083172966656281318227940845789553720102573061694650282717845070142127159246075658996905087095956)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51025972166286174737284414437478103954860717222328672730753060,2896565264570584359434665211514711220234568,14604483842678171126063670352783701,4660951431434461306720425430058566569654432929632837446301788637748338147648421951444557866680786397410994687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 454581632977320898942759557980393132036177862833826049124321700022374209088136765431590431397377395843125328102285959863407477574390108655836206209059733750083814013139157621376058513871985832243847068193536790562351524601302537141035244419317996603831424413234441023955602992797981647489003797158248955507047645610670085944944481562771309337514769155037813567582623994692664938609102188552917321703053477801713298513641781823445077109343433637949846552691671416522997500632950473433271103183114391443365901602187455723708507267734119286784800637222966263019278054519867291201449209590676896163717537863830142908144988014859300341056766567071029587970004168077047794247982380390318573236470241308997678810224488594594411242687550796817933976860357486492638815112897989731106218859358262999356608094269034436544363160665452331410398828564292432295261031117184261670495349229353457088364154492239145604297557208096588337782213157303854679169054767983141465997284500759685518348893313639633873883086814510313364167410276700936689280267726192667094783494802037763025862207381985822454563068537024257295938718601617994643327822036064568405183831863502499808375707380549970093287738756108637329080866209156890528734939373837230382410335848471944040065197805481704167529668463990121738451380969376346572184140652675979696570566083108039645916905270707351475199849997064541932796106169858433286720372492347188225626921418410006226083049538657837978756221896508389080920502539963628189338604606861125170449887954089336468437649110537617557068956223376539842398051448150491729511964899819972498591051395696134310482631212868891865153423350873509154122595258547175293564482827646860425750964148341705619255397626073494916694126100879167593160362231541397482725469176952872270098057314311649312107084170469180291076175593393315411340877240100820229363121380395225285220941863286553532995118645516990586226176817850728254159226132909235168529629969596717562790501553302697131974808478406218922136016989450768591635913849360107413103094850429290590841708771219167147904473259113792686998178615987113949217052462374409451070275065259838137433977264962663377568738550280780989745688166638917185854398882488287771506593976590502144024114725687001734631920897138778774013000653416363320369931558789139119833297209076088454021010952755483709499628906922115109192464659122425278890944283900963157854617225852217201549734695880148039360520764680987785279112932348305708984793468425358337165988444472703489672234147013939639180033317305399231189380161920024660060408641111344177012631741611640235290831397877974382781754050633374189668322975422457901032259277402437934729069639090461068112003413267294030324904550296183979907927245289697714150899226391981889868042731850150803120244938393088)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [568963797782527014980520682380196114459769644730570977331761308318874976820471340534265676619169457613312,168829806035401209379257223653344324098,204715715834671364975213941032007903754,350926333013140101358080030046031260172,128627755303740464926386303138740735911641366768142,21294430418506025786934206514259845263562551551954648928954896,43811946043037579180002533047446033,26936109643867417779956117622106643,8762912169371864912962428359256597,92810974248347523759699649386025763366454081726999,3763488853012987520906568313376,30830500683885788242392149883529761,303082726124854930800897401726894877219,106870600178743445582902140097963123118081358136567760084347430,106870600178743445582902140097963123118081653626768501618321961,66690969646166463485612834520920711512727528235211771938449970,8141604095638547892118309990171948469500227379693858662963,18824324424095979590810715439770164,168829156215831155805727833967507712566,66690969631197032296141588486259545276733544048763995127130683,43243335325048703648575686997060157,36541956938209240966662420811063165305217582475838,37484279964356260222626800415058496,1069699889406013868998261844547,343615579006593158382684746884321716804,168827534078627216128399052611515755077,4753995642296361760984998619719,15701532284777997408693951039669331935401224778,12489800319747866538845647469474096096317975115,1583419743359142987388688670030970116413065863226305103,220660610093619535775259639995359668816,27098339224645602340967028900702803,70713415551496691302927456543074248796921019621995924875749973,12489800319747866538846856395113540349434374742,26286993318060046824709805784017495,128626952476903349506499982482073733491803029908056,281815889340101017833975168745608587865,5068976845077035566169424080637256672264447294000619928447457271229023,18824136287437137713595854646258273,92815613549338165932336335351356388588428772452962,2559086912301887650048164632692562303068771,14604573000963122890918333606111850,92816014962751740213798856887521754038088050354796,6228786308278691303830858555485959812455237087472497601134,1677031148742631264828015352998365193972335,1125538959511611326649943728169652744143338671090838129,25111423254985698341095803805211146194404319159180538088335987,3486193907448908474843516643957,204710522983212065327464236343005194870,3831672420585703273945420019742591548696688969573855614466540440085778290398538363,3288099321908715335158465964669,28558870808275177769406969051884158,2967431068788285424300935087003773916555903,28558831184522514152396325106231936,212697087759231280634977676483300469378,23853213104339695100575195242539651,1412935948984829909740118746747553524223932918770444932,25962722369331634527283676212898437,1383067728422789796937800692584032127330951,4912451969686253803995791796872,40242836260739172444785331632646794,20339662682807068502788444093294119709653084812,546329209269126762632302446688593689638892361587204096438724307600,7185372117009398029274453119819309335642628121213823821926423788104338,903462355100236601343061936721494538136095802498515486730455886488,27098339224645602340964829340576412,265864829109788672645582608886605032094,3307908780684068553995091126943,16950243382032016258489582540312572082906770083,3211666673355196745085684786210872366706305701,418008983130426626439203162146124902154090874786815604953172060838,2177945404801116462586411520497713007831720,760289800081319089916120112205655071759705444489092550627762252458,13738239137268529531071750836051649342720486061,278644593320595867425281739901218278747926050733860478624069801983688388487855,38944454995868555241400827590486705,4437049137593412180396773518006,4575714142751846661379248827063,22068687851214777970012095779482297,6228714456837107865269747637016465564605525986262002903738,25962752060549764190503218990459580,26936753373896624423361110571657921,225985959965216787201858560815813765826,1532670932392497527519646111306931577832975992813005509,340967589768467038818284675020812659399,92816014962751739483552882994285296258935880100552,37484250257424161011815332364724937,25963197756447100751516811624721100,265863855068857623359001335084450589390,53011559360856856585287904925659868458708321626127177141537484621258042068,3379506133955632696903171243485781282274291828210581147962248256350872479920827095,1484751216796856741836021719626562350051278674062748379,226805138048210800606653444523697518810475048555292040265212464969555697961293346094983901,106870600178746003567579392354559949831107299908980553555192542,1677031144685535290778904084764570642164448,353584464723875827563219691251489123041,34014232647260450506971616765847073281657789413167633436292456676602260196,29858074032689555026017121912400613,3379506132851258882105410650325273588529997210824562842450053524260503143284222698,265862394982954168886102676221156928235,121319354978374359577964099074269142554329829452525,329669314529122172874451501947819567854,180786691055414826935007816193742940912,5486522377953713192277177360387315661870836465,1383005125890874026729080467310815207747940216016906996,25151990551133740730670292272982773,22068687892321207279888501615799031,69453588596499879272697118054431434888746250123693750354487585072279702852093453516654748692948036344,329669314529122175530890734953051892473,51025628830412145973849735448800934721741430404921642920651514,1484759985806680731905747628988131621336072186959768315,3773387536591478903402006686474,69453588596506346538930258350574699598297442056395834743926218198640441262396729782792859956954639351,26936258217225494326579274665307129,12775265998220678804257770508992953493184820728499219540987,343615579333458902830439810956124040188,265861258920425936322660413900134558717,10883961594388411895502314369843294200178289663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 12318623387184058933062355199497990080440368383279160630733913781199679942530713478118020114319197865654990417175455814937668020137384258023179198381284363633717678971223361926557523243381512695269082437078990587194578706124476011741802423828571353690588861246149651875901160074437542939877983018800081632521667142467576141197159339888398997620091947957019883740475394993626635527273674339818178899610828791012447135722251829696669709556671978016009187411450009596105951208445849978951434970596496581455905722911151069318656812885986173325247331144057188901810241326080151824923085058548340188978141094584834487253718755532311628940391305274262633147153142947087906534970458382546254872137566519127426715100007860341701312613788449514445914580978449717111171260200737056117351866574900741462797649644953084472323101481150625270612564220179291569014935280802447147928210945570326251902351864710769561830597251933881565534125028228727790727794407382518355582352066528488782862373267258093081210166229575670915100292065761806928478323317604417404486140155796173703890944956367122624915173985416561141081417765258613530572799650745759866091892833364874346985972593410092198351734999815556526246006081709511234159567556817065113612996640405921776238670072674296311655385946479135952006008894487753234069376559706676062761725409032008787719706315511550643699259301648426089340025694845628275106577861601640332807560365463939220228785101858120274636581041453400828352753763920221394211242732021146111163310954299072449587749154681373181222230349828206070747503214782463972158050848594568276982920719647848359038593548046287119294969831272312746182424645131718906873843593901145362215991058600286387035889902070611897940753827216236438182622035249717847601735449298805369152707076346938003707985310346932246196420669358238501387931978102423075354185282028176050006069524602626655912782609535108672440682966438426700500901516771221243689953045422881856608986910238422347651292429909951229058681113637009413068029370348688324917890615630400201489495677344322652371060642682051040851159776864864875187015282966397481246479623458692395132586979068000113286022524921905755327712433860832179538414486549173171868451927080511581353412908327637931665045322364556822063926213383835116661920478399203432312753998469373448998374246126424814082326554209196466843589792740080872554879422327313284119702384072650113426066972663322412687481723565345882473276327484531208122725679277910781282580557465761602382330173884609684277221060998900125553057984867882267088539624685174569673671342888905842409155384457096446208150244617024392108123760451618547911972566826497819657964602636328198053002953788677816783899352372064256049447032006070037321238038600834473852730757147484320149467614646611695520891684551373601410893611387522503972124745219224888079827294117143042324694323265125898560440370786291999569213208044572147881174249316472682774439108131944021459752277358214134407399322083457055480051822688073594075540673641468950197785372144450209482705283652040814408073482934904692411416481589023486708583032519669505882602452604273723312559847880452638671295296247667178626457290277423963142437589810193693339920605618443031949583074440042856919057094584309211125795490377737725935393737)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1328608593064991692509823165238138918022148,24502874080243907596768945455213575,252563705030939839641123597313348873224,28558870808275177625285171826437139,204715715834672573900997509266607877141,303083537579707492335030861186820484119,204715715884220399208252957143729351704,2700649695394573048016898254708855166872601,310731423766811961808792603,2901987844175112253518834066566160379620381,8478221264221176661619716207565600759583795671207059589552682052641886044884407968473242396634148,10397712948859085519284512883167426612877940753313593306163,29856945022911245697644836249054264,3644641772357612848886253530170,307095643360067401065311293,187093619676818545839800549486688065811837476678721,2983764625483357318853965476566567692905538,1406950368939949107073995426726954530306998999320308804,307102727774482833988267077,249914984576170302217004236208143608915,269853892043515822657541853623414107225,29856974723795764439373782738971739,8141586158628819130934744450660123121291832237798642003036,249914984556356006409756594790616247399,51025555327502713014236986527141443220218844025550887855271016,21696115886713367581569410883856090192613504910596813965339757,20771544744014151420686276078546032,310731423478581585657080946,42838301150018850352624696547421299,20609037850156662087422207643233396,307102136325647616044313717,23773182456033116066365503449166288686353067127,2836713455209229205919833761944804426296442,225985959965216787201858580607022574715,3763488853013401896058120711292,30507200268063640285884836541607037,8478221264221176669030409918753837266692657485802459759993060042705586329299550473728017601506430,8478221264221176669030409918753837266692657485802459760069285287143518414562189149982269127109759,69453588596499879758364341110863783503389849210274777506318519081893918068905192936311728102925511808,1782773906576925186282236259457,1069691426925276478632840244354,20384264149274536884002916792305324015483235488,4575717769086439512511479327906,204715716399246984997026656185748171940,3486156429862948599618776083622,4575714142751846661379519196327,3486190283032686928780483112109,1677031144686099795063595677013812167093422,11329464629925234794331211850185091446995004595,4460688102808745235149595802857950492928093365,760341120219373518709685990846736519116872301961751734,181245115454917081531463333616272491819670737005751,4415939601786595675776533492625022485228793016,51025849581606124604633309079950461147110694036358281197202624,15701532284778240906555173642831264095823867073,3424295029990465150713530905590838717560313876390831874675801175895234,5715926698200338769424933321939561551020409289866808738282132206791875,66690577303360200516638482261790904947753847081882024176364746,412537369732819687757008136026034373599837224251254263575450220874286082829515,669741501215052879916647627000404743662799,3065359284055871379528296362861556567109854061060004359381,27686174078150732495929375552209169775938522008653948284658575040688470018432773139670,28558900523671823842948875721419996,166622516746566801052537326826568218066537817582815,139213606577682076026877718164925830325994923633889,30830530399283614961624373072932070,4475533819449107346142040647921916456190194405046912484775686104526055,29208918073456638319475421128961257,28558900489820129916229593095515370,28558900489821458225918097117457644,2700649695394573055270453172491188753542385,26936159180811654735048595537800434,8631775235681387348429593539800213840495254940630431837427,3486190283032686928780482882805,20608839766454406722777650705673462,20771703161649864030567636884466935,20771703161649864030550040403455224,20771703161649863904442656183233785,20608839766453373506935746203692282,20771703161648535594745362510720251,170161792617151961939710433719761186044,168831509936067656179944581406440500477,12163153803728908424166984909817487608299441438798980066559,20609156682731536332827301576125696,168831509936067656179944581402413968641,219335195448358231547054783704747584770,281815159004974888111431009471082802436,7509121916554206119094490219109767277298684135347172564311283018771721,329669152269845343808517943360749448458,28558900509164714061614321861700875,3486190284213278529707490422029,28558900523671823842946676698164495,8190464362528310432706339122309323043220318042576138644752,43567457720965612307584063237172498,699390463299542534928557318597168717412038457024966939869438291222,168822341306391234731265132677156351257,310731422901973498257747227,11794846019970925699045945540233237974024161322063559666979,3486185447329408432867503811881,307103317637965220652395818,649255884387178847676771631,168824288417713192375265654303674608948,29856974723799454148540271345184057,168822178997587138295674115818691931450,6228813244119153518723571763990166960690552828405149969725,18957016463879331029275642327433270256309120319,1463489344625859698052611036158246186233755467154687915976822674931421756766497928435845759425914484719712690006716577855775666509901985575185735,249914984595977341221788373191983148360,168825992159932977289641647120147557705,5070913132336810586925625683274,5070913132336810622109997772107,5070913132336810622118587706700,307104203189646202951806285,307104203621991767179373902,307102137334557287206759759,337644520274276282092053875058699808080,168822178918339627212551459005925436753,20608195960244572039478378723552594,20608176147164036831886691772706131,20608176152002101293591043488787797,159315008614364776814984670153079013907062977080662,343626045086539456030560903396578110807,346284501078109287776368517517138799960,353595255054926325077339456348680695129,351601413061248951267983745758260178266,348942957069679119522176131637699489115,356918325044291887705864444377319976284,351601413061152224214249216136198597981,348942957069582392468441602015637908830,354259869052722055960056830256759287135,343626045086442728976826373774516530528,346284501078012560722633987895077219681,2613538739745424575543158088905566338297186,8141604147157149706634442788975014735214392130726978202979,168822341306396070434471533604112444772,6228813206115516428318190507457458707338423374938097659238,168822341306323533999850955709540117863,307104202613185450648382824,2700651025677343301483367567656969058528617,6228439048539856300174950613710634472775199605318345665898,29938074651652084873393535770963307,13069882289506709106649945738748402399918436254865237847404,13069882289506709106649945738748402399918436270258937507181,20608176152003281885196365321383278,2896652329409956463497373729284106960842095,2896652329410025795392390758504330125454704,2896652329410025789348794786198908994399601,168822341306396070434471527001673477490,168822341306391234731265126079012580723,1383022527611862213554841639955647165377908,168822341306396070434471548997812530549,1383022527611862213554841766076227941051766,168822178442924711617564414644201729399,760307501042577265465805431066695649136739364051725688,168822341306323533114263102988877606265,168822178918339627212551459005925207418,20608176118145094614493343409155451,168822178442925920395665954895064509820,307104203477876579103518077,1652315302430970900228432941470400241123204817993215358,13535766957514513614671322656525515148651715248865958309247,20608176147164036831871297804348800,20874880575547171551743081870359819932884413825,20608176152002101293577846396038530,329669152269836880294402676062508952963,168827615366779991139557355400769580420,168822179037210885203402519521574825349,1383022527611862194212028526121580370079110,168822179037210885203528626911700856199,310731422901973498258271624,23729375882527093594948008260831531813942930825,6228813244119153518729553289971199082118493859386843639178,13045362395928894360564859093434723688544308226314640371083,106867608747449502601747325693417256456555120563922129139084684,760307501042462914639459527770323053570053829772291469,417983469433201189500738309209327491455913356622196792773176307086,7185243770265250372906869105723863181196156753656882520368136868441487,20608433644740970368546838445338000,278652765851048009010009255104319790124779232482009463226500096361989608156561,2700651025677343301484253011425283675139474,92810974150334239034388450912327590957010816970131,31389060583421250387415162856553333388752545207813414740853908055451262736658552139156,168825992159932983782949604261438172565,92810974183005333942904753695566376666061112192406,13045362395928983590773559481585506571979000590970249096599,2896652329410025792974539155303868258135448,4152249781058665076662016800454262086392658036658685662762855798255001,2896652339551280122075861096601759134068122,2814984561349040183077550967537661593595291,28050395789628903723804940300043905764024136375175848612507921353814420892,12283359695003922595408359469363752238750938003311918812965454269022870987822860961020946524777885,1383022527611862194212028526121580369849758,22828657052026032183736314484837092258141169585909832607672172985896429711247116709279,168822341306362220511468280791691996576,2858540704314880681440896830166550954716577,20608176152002101293575647372783010,20608176137492630274954264406961571,168822341306362220511522323987220573604,3298179350409077466809254391205,418003357989029312449641819445872705451887665009830108819796536742,1643327066201616404600046536799015345629251986874543528,168822178997587132539803512284512267689,168831509619151379788204296896264416683,307089591692936967499591084,168822178997587138295980360588789722541,168822178997587138295980360588521287086,3774810522093561772943270955288717376026319257373438607078389866147248,2967431068788453814372965163949041799015857,20339662682806987491998314345170011718018149811,12489800319747866865701720214785688229162102197,21410109355994518192183864670239988156816207289,204710522983212065327464256134214495674,1383034494476966810564273515937383064808891,11330003710976084910948662339261036257350561216,503936260985422420642359260183343238364242389124954123178939493827566576610753,26936159154215434277492537510374850,168822341306396070434453512603163995587,20121933111609366092011458269392324,36601582959330547510726,20608354416571813961219041644522951,20608988302330026630411814737292744,168828832142977017508632364917365157321,20608988302327370299265200561860042,20608988302330026666449407849278923,20608354416571813961179459225923020,168825992318389304531473313592840039885,20608354416571813961219042181524942,20608671370334500128080759590759887,168823639380576855989172765896904814032,904025729798185970027545022514633017505628662603918801,1287149617869164478341844928245829848423286092329397714,168828832162799778157782524793465613779,20608988298704577697422607420763604,1484759985717477730505994944379337447335234548919709141,168830211683567894970363745396807183830,168828751290655310164394967999556627927,11329720558159995251758861071429157885489655256,168828832479714846656414629013530095065,168828751290655310164557150362700099034,168823639380555095324419702573639347675,20608522789722129748998013470518748,20608354416576684424100650412158429,1287149617869344158730747443417818975713180768883191262,168828832479712428214479587197451775455,168823639380596199097416490746422504928,20608354416571666387266451968110049,1269190685482213088600977230090383314375377589721640418,20608354416571666909717002951077347,1383022528828856267482584420665419450559972,168823639380596201753711564577745153509,168828264265234394896695757793676242406,20608918974062377716111806485245415,20609156662172713110982586842754536,168823639380555091044721005688313261545,1101573983068170063626164492840734770475526778312994282,1383045795673804211935968257373326161751531,20608354416571666909717002950847980,168831185417489813480774727335821192685,13462201168067369856668034848506476322915622875259474554350,168828751290655310164034680029366988271,181237622393641338932650843461197950685813504749040,168823639380556299970306389151567687153,168827615228127077600628442107317071346,20608354416576684784388618722651635,168823639380576855989172765898784058868,11330145273093103136264099255681224092866686453,20608354416571813961203649018736118,1269190685482305645404049558606712859115668801893969399,168823639380555095324419702567196667384,168828832172687578156315582953941380601,168828832420291306329141632967599730170,168828264235518993232351113125825392123,168828832172687577565857524239651220988,168826235865795940937318631181648408061,155295878877557955043571992769683579871121451265534,20989997063555553804576697126875016166081270508844431455166368715423452196049602059794338753284745007524338811825525845476519305749310975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12469406568665591055464322487815763049186668944440319035628134015764669067511218910746091745384137674500020058316112196263017496534360420241091004618702718117057767776890397286199780492213764634490747466897959467011050841090758781699746131962334625070009558896698851018144963071802823637037614470375746951566395215039697379867911525024645502878818283037053159546082321068764691866913727572705315638209049891745620795978991320866115620962579028521501612638327654175351094999885059151578838827183649106731598248123615188659569763124200331273245099689660670596528382033840176052906525486835639503545951955372222358599565716724685079937958876217736964544806443937004198316775843886470332756234792021733164541602677892672813597440654527513658004362506131208249617087455843642258715980303986970856989875073791373916706893948699517372626655694845495066736897971703978297688940523328061643935443002654728243065147711796886979626745401251116175799720267516949058572905798468538682957577617685042679569263740967008776404632267540636887654180446328764021242304812806818869681618111856754487928182680753509965650052760538132361404816948970728313139189795740826893962654649854679494470172923482753517315467541993131967270723992152247142382775267907551463398068790583287543653249591108228997526204463179217225452388984492719034547291961859176757842333843360661354521797754768410080318407615743719060064864183923816340808537555568236844751873711043596111021277165131533453585154763461048377519098837623468247742364941406069220715781439869499565509865952330013432000943342768457854483811364369155294220136122250064379680449438981365008227734248308902939653895738217538650375988149910191290704434714859715693510306173280169729298023483831537259449058450276247500663040920089950624211525599657706681389060237077616372897414040070283906781798784936570856579938309080813770063618065923377929622413770828399145737273434952148493854187802876992563207058366181130717761530331490831300432443339412966814932747176271072592395508004188180087079432242276487366595837716079728922051556116926364710845741440737254001751945828820540556387066804906126280435540002083672439476432728705577162279230880248757409769329594632845074409947951791249871310475951437092921768716963357985117675989914750242725554253919726454843477894965729270399219196048161133056718528856917893710373148775535167805410025443333814552733451995513505523959897385028248562890006852366034155429418831810858218943620130831563293111263239150970599589810490501553526837229257871648137105961632015520624805314303226073468306183716417878339054544875873662011623017761812192944906071131230777140289817287936789613232316180552535358178666882322371841329733978770469256829809121798585708682161407747991628846641874886240919924223915678926519916941158965262984688008552238676660312402949872822062344884843728179550471083771258525409752092855639287178377178416035771264727535113892585219831543702844001177044943773251277076735990096778317541289159335308283741651822173081985510219665878878806410971471769742028883429259922262938443239797874213539978539536540595963479681514126427309933710988748335909563044330892442287295263620140408530043856344557657132777598484245839016354125484787712001670067019841209105957297193662409564562488365899972074437655894576500300459701740321580975034410893293637336495823602532545303637765422856284778684409016881445195838583785388465334621968587437186459081072812437584785408530527808887977266573843200900554140712726092378032691947122050614673861395378462802765627594530718456477700214846641721035683987798356266451062944470318506133802535043530607974058960369987677865377644138836658210592985254109155483072721026940119528634739835431496399857396851011280522350325970737541286230335045941486277280258475131926478765863307885257558845901150296410766144782849332980963337632585926958805295015860220133405364208692152265858091836061425025259752850423441925985721793430352724004433036226051072769503534598586537977951530548330230678656533334400508478561767267584325600060088729181801490537787095009323496924236410997175496662903642819983398402205548619750053094640656077526030127218341329753497400490008651296153038929510542259792226337507952752467564435916022090040812401411066383966228032154827297734915442393436794646909781673070291891830136654086245847126162306198833805083548220465470359042148702184236716662488)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3424291738378282863059901922902870239189372320848572507321218011508224,229799003175722169552807838132234338981854355814274171311475067448206851321351,6228439044155663653074158187272998938803346534143084310025,10397216089820325526728917143350756932406544283031083167245,568963797782527010504611554692115672453205640302823343685701238356303781984912884801145423796583385902619,1383022527611782966049514387904567601573407,1383022527611782966049514387902368578317856,281815889340080464324028177186423057953,11329911158160047473269522006619153128476913187,20608968456598753187168392852811300,11330090806646666723894741327123603706656337445,303083537549986050617209456942322560551,20608176147166398015112732627447337,11329720558159832536898331718183812847806688810,168822341306396070434417483806145031723,168822179037210892287834993336962035245,168822179037210885203384505123065343534,51023372757491771494602119997030406236161502185417002398854703,20608176147166398267367088855625264,170161792775625214881192765503722892852,20771703219679926415299347296431671,1383003253805665800854027523999750630551096,226794817456683780523549976649307579883767147322717668288687953318227712125804862630014521,5397725662351834653604645383740,85173945123055297324458834018685093005379225928240452900236862,3424120579788684536597282751470203340172688595051292069041986989043264,28558900523671823951035279395008066,11330090843865131735537396742981179479553486407,69453588596499881154657607398106472341974972358977691163694773201604324511458962240190942492718378568,155295878877557954881273093396436676674589727141449,1287149617869164478342088317153819965976733094620180044,249914984625692740376691234898991296079,10421730024124366889131837816411630191726442981455399497301,10421730031066276653536518195229302606165892059474362281559,20609027935749079091777653163077244,568963797782584064920872945020426807737648554865626323464617743489718254436205850958222884431448877674208,168830211693493176391761420719984488162,170161792775662696157023862032029888227,20771703219685092566575273360699108,20609315193465016064791218317373157,20771703219685092566573074337443558,168831510064860572209565919847842721511,170161792775660273729961589754889711336,154930503647898971346261827475425704581024304344809,20771703219685386651492388765576938,157122756103915931353818817288760485625712011030251,1393965406418169356782086570941676575436524,20771703219684059116484613705248493,1393965406418228798454825722890436532940526,6470933559057430390727064125932253033339508816843073134909637226180335,11419364609377562429288537316592792643999018736,170161792775660277272240863867924590321,168831510064860571324122204309784243954,168831510045053531581450199822858399475,20609315177743814258525112983498484,20609315186207180475580648375332597,1269191417214444235142902352633927101127765149913198326,168831510005401971557370130342640758519,11419364609377075393924204378856248477869420280,1393965406418169377333825504390372545441529,168831510005409225112287912676227428090,170161792775655438026683078456532414203,20609315186207328373792411223994108,383589347544810402318208273357268104804744484959616718665147984571864074956541,307092986236221281773498110,126335341695266617926547060560843430372561752938567414515465448040137788355469267410464511,11330096293039682001040569639095870325032824576,36664408835248551948159162307660655202126579214719224344081459831610912516,1034939117892495670140433836546203100037999515870805372504908607190409018681613841875723202426,1383029842179407466720766232325230005858172,568963797782527014981188534101067784613393587498688903894868691492801379772110722538759592533289131421607,38182514126311107024698543893469366669082106936298903623858280354441294197751732737116036335457957228152371654651,760297033264070643139975279189483516548135865378450033549060878335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 194105058536839794947067492001386691636551850032040700699348755787242492664203286328944950423606644105871931160510944514819233046526404654718087341602479219527063683543366014763018215344769642037000285774161546745218264680199621103194214031192034115020456158295075278552656122510055294551129358435646703907205462692945343044426044222930048532889760631377807945180102703827792100967933945716912364068633268783885334417371006312476658631179396940607506036875143956852862092039113701106216895377460867047511073407937219722665504852632573940927324005927686600908482390483091900714168640595464689586743286450573841659204586775212414156634135997770791301426416010084631231690126074222911999740623440178368419208380863738107039770966755211940791185202410183375370822103406993881216908002683207805660497106028594402774289147933684377789404035338317336188816213400875391233331854659007473305305664450818778104218499335773661707411428600000069753558102552236706742044792554264452728120132592948789834363116680675816178193822282290635891003809464134987762430517340033857440471874204561333924207573366627179322009166829386343888640995357301506920835830575856302128096649096772495834893331378041253474725503484956793601438230863680861076968951672200996423271944014040816274838724448902141074220250173528675330348218704003863451268092531573593619645321454317538903700419757579549131592682998320156815723488196687975999458004424808386267841567014082145239098665251259689742560813296440766201874203620944587644628493700288895586478822985239471501059193372564744153786953687045450180632925222992018431744126696823614259786541498770577415598825678702730863879965698627148209006240354076833160813296917019225100701711151774042860991934927743972184346458793648287859451958383817953951358734514887506807543513604904881121862481045735970385226366216670860890261984231727888013740394385242808002299692746159274155993707427115902290810384229899212433954901232057497169896135119704781006294742445315641556202515578204717314980894585944620649764552015339297722357278492829004094093380865288843802249287583299830628360436401889091014628920194260887697032314269150359710481110146786293324204948710883089672486854879657881686065345122889006646162053783359125003571953127718551506636159522073248155254783367096797877568285309855237745534502557238414710516046945377036378461010997579577936157481296947926998039566419130587613269932832700482630611646284076674129385211168630013557341997282391568572247978390608801112970673349790196775726511566551242918634856932300819847033165040637260919687485637233062837700925475063209738945411406777276868050978603950788467226716854908811026676521412591425850871362417773676569519698684996241000286213752137452340266152723614034031560559070376088709999678252722550901080240184703676103856987231345187804639777481228312758934560007157641343755987533149796804346908759266344581392409892618818310696815501088375168979894489512326656427951164178740626394328575416742899881367660369592554263719413897208707280364881351892600665894)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69453588596499879272697125291878912711767850843762577558870502336179455788953928450594742888424386635,8478221264221176587504637022508246134120898548499215144476043512156195631574068000004483672289495,568963797782527014980520682380196114459769644730570977331761308395113513132713082882599982465076345024728,4660951431434461229308582177283037827219433543984042772294802290817815668606994534935235382305237475526816168,51025383619145676458550065178484277366401796136118355826848176,51410038057607157995763776660248265157182834768760706580163400068242042186586662129740428268182865831616007221686,69453588596499880061906355521133869949777649770748306177340795559035461993671182122252700735628227045,760334908792742589252297852400409917136858340888949242,46299609397482001777272615093195723077215620768077480522744537291351576559364223885516939869057149808653541421567]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 446989679517018718257155102717537888298855022948968229133447781269557525432596053009076969576367803364255532345321494840402715750513322354459979611262223475173194700656398717719168889586586694265758405650949195833500024660593897369380079108028422614440922342813352485955614246379461514923660641032200914956930120995379347597539771132684635558217663000235682907142017296976202564736397691829396626548683974863970954864481567298175726000973796211192567141527443989484745235709124680045434420888595841473436207759271948647773623654703357217321957475749172101488075752802267645573879444000170412310034149774722346653027744816293076436574131460362329112077800890126062157306648737018064186114025679294529913596311186908659295837062475561063136966161261476044626565742307789279914696349742075347283726012487839021446365312791380509368024698454637380629267532672277980620303069954108252434318298974919190418968390916704549390442971818522889198659822632254248370225665947189496762802323293575407126857940872175602875378243740845401569275952575499416411216951173641908255568088956336683605429409009625004721476439839197378726711999181788265465772562776186860786465854405359400545304337499102179525126700684565285576418321979715235067681313253427607845767988117576310205715998335930402185753946102119194014225772491600301388099355977053932355304718474707346116784393907494852136576494345178655548221764285909397191892901241811886769287737665916573223776672598375087441426233481224986692536741678448666447250897620733063590647101689413714206563948142879898702720087280595192237186739925045578508127519836973998775009634156877325535477489896734221753817942143234816045417378314206360296302559635866946210133517154057819389731006846191381426215309852117291883391895091924168095401598723425170497954794761433532815231709124008294485013343988272151566368749443382502364591460194650071296650689959764605766224977082682960012867211062034302210338450065133780395271414620362063535366126950245514625173497992954878399581966496046631022760350648074716045837642277025671806607192870234900952133190523309568190849424394002856926841541367940829373471843642334558900441364083403610434905611894390295200018743380524157720131822151821865016887152731667011199290084903013851933507053823089574075641427196126905932738483066250453651470386996450653497182243446190033158262758615846025685204619704171907589805340912682307770501384955717186344156964565994360410465145657492476360601990118543249043214321691166052447439627808677626049815373738261302659760985263627194463875480487636795091735222257233144046864241075527234832040108947389580123370224831536666838382328592352857486462943781419984670099297295683705468570803658338253966252715739112698720525987182642434145154509272798721)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1383022529072245182726847133567362114236960,1916635130348331388715345933073216810299937,4660951431434461274127849808706783761273727230060947070189259135902542773631899990282595776060716851558199842,20609315186202458072965614733242915,20771703219685092566504891193176612,543067527999869334508511982645774845606340755350862803582928925221,11525581781201232358636974733854544698857293677847223415336,11330003715628382896223674959343206644201304618,28558900518836120726613357396537899,168831509936086993531975224613552534061,249914984556357215335738295025910198830,1595444615418299473430942950063171616443933553823167026,168831510005392297199262103921676988979,10691814410114751659660410871016240889979208106211080450614,34401264537855543892709534736855609,10397216089820325700961465023922711342147842231296270283322,73925378840176377999426323790602333483316212390449259256132160,307103759260823715799872066,303082807343622610384487195272924115523,12874064117254438206775916294387100665010243746179501339207,168823639380556299970540613720418300490,249914984556357216664030039491308466763,92816550169756110000662157413202391119126471750222,4660951431434461274127849808706783761273727230060947070189259135902542773631899990288640700306695176784556623,168822179037210889926075269159603188305,21807723984369129045471271039837291928857440953036852426666112346944327328373989737613851966741751727006431532797018306105625045261988441,20609037816302606725262097200198240,307092100792492549575291489,1383022527611782966049514261783986825900642,4475533819449107346142040647921916457082778887560129930785580531167845,707617985767389480947080210051015745560012561178855097486914630248,307098003750571934491095658,168831510045053534237781386019452433005,307102727702416443855614588,26936109645076196025618161952797330,568963797649084879651846683483279857508558249959901579349369901257254746825498606241467643274325256319662,168822341306391234731048953297972802248,51026192809722905915325912894420322051022770037928708023530245,154208865999145605657357600560555242363,2902094853357657266989951594485163613303676,92816416403396543911404813743596606928921666827140,1367964812139688277265129277096307114247603445994632070,307099185603391875474273181,10544329670682908706147159951318588246891424551708488381373,6228813244119153518723571763792069954642533452227322688457,1034939119167727885580119644629982546195410458592541452173014662807616211447101711770976367574,11330090827251810049000612552492577106508133339,3831672434499664353932514997137858079681707178688160850349080213148052103188788188,41966041912363251635527974536732210381625879039156222285414942260694430685,37078760484187058052609312118748127,1383022527774170949956301633336081159861217,1383049117526928331001226023359311098426339,20122250105261290923157007746741222,168823639380556299970306422137990263784,10397216089820727114380355000344568163732414171324856415213,8478221264222026838634344855622405772967380674157657155922349768022762308597576648802254683485168,92816104154842832682660155841174585507300227953659,210880595471421585163621371652893628859353937617196113442020847420319871636973693921670143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 163150320785542235359134531145288683077136413796071046676974738024856701323811187394609944298752371732053113643721444573122754295721330003037377907419694242201321529506697226033085524548353472955821667290297971198621334785135939672215032822273256589952730781111437261960629300534404318764487410382760867446975468044599869050141544373221900918873083231586151410607398737749429036716712505269553101120339021273168939165909090094952391638893651231233234013993279800933543942966861684086986032675824492784294798581764958026739264707539007627358749919899982846498166384748921899165985959176979453259211925951954572880970467122960015826364091861565640607205929887382799260449402404496387283914822348498946274516965252200623697285086001721258523509728790335297223566717102347660060065875654289638704251046766493690348496000391523500121096627312055784340853836211189508851002079378335821904494035449561297537173316146572779171112471778049090690385155035910365741873485304257994862380967045298497585476925088456281444272990480157253196968408480465490361515462910411056655598366850679463843947760499482071127709370173579175742279782049840678599345595498155314362635860479506790088820145087483214759977803256593275680304026125896612019069785838872298915881954134435256407959570657094736071233285036127128549402461054276526302882719248399806255451320386812889348564575215430711488680208620905985380758947881026099299185203563385098750092260427453193228360147910741748206199144025593240651177133849861063624251642819718326484854894610193649095628641000418193835294660486167104466404522820735062896080091588559582487794313152571862291356476902549567018535819176968988402850864771006293321717198357592471491811096702191970897786578877615395891027848147859749365769398995938759739764001718465157979484503308822471645874286199391407045147170029842750063062282568288870890686740389194402046742205699022260258125162424367135226496763689615955195698200421168382445808914045228016405281364076379509194368146180623594007411818053873567501027963721943187536227777370830783827496971556695686285986924622223367306731724800817001173586328793184744957100573282770964122673257180988035341938334788253431349517028017412462244908257040431507853950206169727265430793272996905656327650433595905273408245842923393790226883088329946433054034511882865839589661480685532069642533527636332704824670195333624227918096471143140208084669360296133769065806067253663204614764347508501763146745407106382549636694858025687613338085908425513875018489633045998347844144596586046664282197221567012187130374462776351697273081083455851469070538531114826636337819968482769443722661444565833732263192744127857307647300562916851799652074773620309222451534623103147251005892239866467279849599199910325675605143709536255456924054925091993296074830179991635100663483458397567945452271530205680572901989152220396366754012035430209580484706075211930007800574591404986144155402998320029358366299774889735075406678001366155963528448099335004253706184226918847167502795712267150472770213662845175424775024794421337)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [168831510045053534237637226838293230607,51025628830409587543086793177544389121603617089473680993367194,126335341695279282907163275117015924646959265771353680398149052669151426796576478245008564,229799003243113808697726162155829437532382391829021735055296926518678558553410,15421772401217888845808374239148326336415480906884601078461795902032351444205057127780,8478221264221176765369428164200911859103398238992156847353357512210957863763810895031161560610198,1496454774608204464511978438566686694120560096914635101026192076158359,126335341695266613178024247624102922253452265530103452576576407509395068327290922730632600,66292422911420253466660680319911802408224197491255775827441051,166987892106895541658222124292276368224846108439965,1272183841682895099308413577713369354876445623978472862,20608176147166398825813442111780256,658902057888150384533255585,18824324462786328761422470980056482,20609315177744994003200797865686435,1677080330746897808248715379322848914584996,1677080330746897808249454311946304472364453,204721720061820354197479971713188017574,168824288417713192375265654302869304743,3644632099623214617723770680744,34401264526974030852446775298766249,2314088923813394901032705828138933780231594,3288105365504759704776342025643,362235237889215553511820439357657331116,3644650234838350151290476475821,1383057094192917834011678910033851467707822,1383067727936011968872145086932388355257775,204721720061820352868215544289230992816,204721720061820352868215544292989613489,204721720061820344604002128479174407602,1677080330746432341585756648894365294179763,289792312118946102543370408370160416180,1677080330746432330696274164906578658080181,13738642069474773722457429373155715614499452342,13738642069474773722388520158715823982511797687,1677080330746432330696421738837172732212664,23238759524052632303478582297091194998842242489,1439800539547232140996819523954252682123783659141477819,4753999269073766559479314789820,168822179037143183881746559992517670334,36997413005813306805476158987318719,30507200263227199137663366091027904,3486185444968171148246816437697,4753961791487842728443412231618,93547434880024314896220775077308443496814354904515,138856394188505255816195243474359829860310886168004,11330128955492742176685154533340079342742189509,506866428351887826740968847706384272673155283735963617433548338630,75533641056374245377919436702687372902493537742167629215315400,618771587533817818135916025468415121126031163818435049857160852938,34015230206426758912354645398476536875148572693278901893834514057159357899,9220415158514405628379275951047884587503383537073861572044,22838576620705388896460028013493699188605597133,28051636129848897650489238053251262082745893043734639019526516385199437264,28050395835703031377895439298011051032718068566066658670718956945998460369,552516585762063017159112146,5318293178828810115930768192979,1383067727448956832561117046170193566643668,157122756103899314624519097568879076086946659317205,3424295029387397526424073705584373206280908133500627641342372977325526,83729506810459383200379445045888647289547535309483612894298659384890006206358161210454707676858856970669883766231,28641218584525768019386230357013978,168832076863005829582693676738875405788,229788842686062778002146220680747396814157533350174295937706247388128478344671,3288119871729151351594240882145,307103758846492568335726050,51026192887548233880171713340360505737238076294977751194547695,8478221264221176898761914965589168987057172969000626694391173201262213027239085211410776608323059,6590970067117713138930574203469243839865953043396434449454816927340750118377524318952407910481950980305075150780678308956764713647493962973745260727447540839935]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 103673923781472961527987041560002813925797083382618859988399859369584021330323887572878309900399166498828815545804062647901183134817595204704300487532805597224136146691926325752804101254149916536897092306205664223047166315006479941945664300330008476917640177432983980768936443501456165441527810907833623943483532627386042244456194958458116403083958603462133313827755121696240367541276604990487499000068891111422189127903625459881681521193211902129225067365960501356059817337764863772961383096978112743783933718160059584818533568286041756938373302025013266356614212714545311871430733519443312781348276593217432916403585508985831813720837207136075267426882516128703654556399287084892185160112946154680384572856522196785011894662501230102506833125902034756642456627676566911287411693826691788429464602785697158723607236545130656546509003103279971247292326565787706724522947738248605964409989585725847056102376502768620019053069641567895199872492488337305864911531154828234029843163762903302750025976141992734593193186655376550321362769634760931929846501020391913980502894464161662477529881174669447850232837253043853162322048509294386428108021298665117655930417464817634960011482407668776372835442379812992827442091647452257350415408564778776994638821179964182891395395983663486962430459694866524220774206554949916375590710736821897755305815114643366383287755537987538482839148292710263375728459526869201323599178071100372791649168900666583728711746128382810333275005933633287719527207728588811053276138543656977210290020938278499466936281100212713275595281632786537658368032025184733445911866859859675268051427930925930348300757059244203199565373742075726863387564343861844364372034483843272997594582567131242450500608120581695054997835579185784895510513829585204081880273749047886411537988782226284235000087610122573039659156641648430642498185761317947499696201827032185279876762964081313805248038592350818604871479368537980278499163578755244029615448069953852027939197736641728781771270211219030313111072241563588912428466561402316483973068039372493286810150544857229648461122590048897239456626734576692889997532107914902542022477500118912638260415697961249988315687672442692962248340029185596135780018963720045080215509367437603129869714758233455739500317882882258396415234752397443818450879914624365917099868018651496932722467397479762959358982576097795221714087157199222946875952138929840397854675051781525776558405235841182681195162520163259109238752125773356074721968237981277268557883404423231160159949465236043783080649016793288176257236353598930964575387496475702605784521351553917099719303135891747326839144121819835091551783336671931458201241170870158088617491519200784660159342026421204076302514480487369467564045260352449360775605714894691945668194122137916684030045514662494878755387377772736157913219886941175092888192683539097602130842638292630625157535462170799394571267035795516092406426374992704017203762118192005517462257783562084336445410072452511234000894743511342220019018267645049072024167305872168351554863477413734105452661941983075935119117902544623440288216315071990816912615342855018925104)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [13738642116662367572821943009013014613543499360,249914984625692740376673150131199850123,1034939119167624095154374636536651139100280959953848989363811745676344984192385021469861721917,307103758846492568337299262,307090920200847634854852539,69453588596499878604837986488387552332363905466632763546535606465540576902896318092406964581648414701,28051636129847491383487198832542785768398303181158593737488371651977951219,229799003243122036220512768186040212378295178581546648734625094417995301599221,307100366086776668247308278,303084592264996000708834550127276603383,307100366086734873920550905,307090625052979846950893562,307097119279671312225089531,307102727270018103069915132,307100366231041389904541693,307098890167084796155803646,307101546678511734867900415]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 123373151257966660492090854666120498773146105254365353117802458576084845328900768369504312811571155322181224937708171012642437519493580119079415018505475161379439313860742581614650513843395108687195747783947039213058149774330601887263572496851615324181143601607457774371698296979850971096988053750438482382609120804381169180313515784569581516683757246072404958648633757362626606597863626569139619806060888041334753109080256756428548941190503931518203206255165061600209814488845786245993608821108397051203850925549785118546874589216068827312543987443603099274237928583125715720183714033531466377315816358506331991473843097674030451421116793703378455999487626589162271704739655276696299613874890077065884062697727561068583013209886356150184890514031693470178097105933062999692216956416391769553399382142863533020149054248109738281457581864522656979138724034442540895127203003376061756431088859863346236889081944440647649017916571974519620754049333554585428941679991707965333676056414510872971398736381347024072213282657281839475739405466021499483320723484500813252450734017883807380757620358507071107823755406634441458193200893135664147248904245286139402155098150253748680348259963312713893016930696008502658582613402139944979711780414185523260413331421263746637257735039829212323849531384790904405993963194226863580763811176454857417280523593319612057102929870629512211777843937279755148559970184172091412996027312046134892129541006538348454235716770529254428057489103658478595055084461315884711696045113884242599783568370658620434886553606456175081648652820363820531210565722184782268007674305463581305083245189988189363592843231731428335585432850998645110869764224328101414904564026061579800468902832332465946668345939698647216263035078131180436750994196789331135285931103628928111241935445313419257325948207232088727257051572756078975885286641956581014691299940097934735299527876295473110973333536202338461078612913047932782688380407430689962410653502020405582705187467845534005979665678654580344006843903899853090589470967706162705292202715667007522436522267843003538387603094839780170979188689053570694309462840782503548995484903866700589769149172477784658336369301901637771851264917921284760287096916236368127019013978873399386917759306398031893227613328807830715382041051621966030103673239519325943281728996794915697705082200040114489741962872025977208303803737664713804208442123323433051063359332802515393752599124920399078348794030012569145839116188496189036979238794421351368196697454879891597771682952061757410971664437328846143947765851585171422591353628285211894975694441976338089005254643671150366162808598222546756781330992680013740540508304621043719287526466575659973448672285203934527002136999191572396957303031826532111889244430694949092731688541506552882462290405973046346999439593965412)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [307101547074766929425348608,307101547038738132406384641,307102727810639174354548740,20609384512052697583470185241917445,168831510064860567634719243005367564294,2945652995763931767287989919828775174158343,2482868979834837340332858337104674228025353,303084592264995998936866233137473271820,168826154864920218476663832625979865102,92815791955315706616874436582108225527774368479247,168828832142987897545842977010933577744,168831104238376114281102819664729487377,2308644404806924180816476700224854445799442,307098594983131015152941075,303084592265006882073147864003897473045,303084592264992373931411735036771448854,168826235994547749209194130202132232215,20608641670656545734298903735973912,307098003750571933954226201,307102727269976308206286874,168831510064860567634719243004830562331,13756440321049165389552603396005954453559993296551983462430,11330128950841255279879604796562869351055144991,319035490691580148676016214251745327138,303084592096632522831918702403657152548,126335341695266617926547060560843430372561752938567414515465448040137788355469267410466853,126335341695266613178024247624102922253452265530032671850739545548751424050578954347722790,168831510005392297198487480374837655591,168829805926434679446998335178805786664,6228756367954498437347205696143498767559675806623747815465,18912414990099242441948410590653640970199119914,168830779600965699512781719998696896555,1383067728422512464516273895017661744822316,1383045792915356880874062059966159030597677,307072276311782751577665624770953361455,168826154864885156086120146227679475763,5715926698200338769422375649412851712092306119047789062876171892701237,187093619676818545839800549484326035728715359729719,1393965406174711125351610711511086850652217,1406950368939949107073995426723320669208317021259282490,20339662688789892706608550663680876160731068475,168828832142987900497412100795398633532,10220887061823655175827568975187399928815594483345416733207042975003755468753661562911150327536832426383882301,2613538739745424575543157350240460120275006,168825992565977314897865096916988901439,2314088921054947536124418528441896029141056,1439800539547063358948660137107611612725511119159441473,2482868979834837340323561178091524077140034,1383067725177287339243799715345074780125251,20771703219675794272474670897051717,69453588596499878604837986489050160433096943614359191689725059122728302929735404532816241383335639112,51026192782777564354331099266401741790598375640643674745878601,168830779789147101301038343080007448650,1383072382261495318110684283108068267178060,166987892106895540035550122996317291123808255883341,8478221264221176587504637022508246131509501623941930340940080301369716130730281973917870591162448,1272183841682895076711213041666322306817928355667949649,229799003243110516081550851892954287005118378694889457428553132972460292192338,168822179037201218519518352126205802586,760346236322570610027735070340897271775888557424785546,1034939119167624095154374636536651139443574927250039034285180315619358176667196117939440957580,20608641670651528183961229000456334,168831509767683630549006364650932025522,210880473891567891998775655942105148714270575061099538465991012159820347804517228761856200,1034939119167624095154374636536651139443574927249949771414689615041622464240174616502211819721,30923247796990458043951275666394227768800952081517143338389579219087767814,6752628889272553057187787548554656824533794053225002234836591144428326702150611402098666361423607153517771019,6752628889272553057187787548554656824533794053225002234836591143670090473041190848324429183134736871994800423,249914984625687903493055345044796127529,28050395832416843911165161045222651545165963300887614869882939364291721637,55317535860920754644482355597759785762764047101020047519372651986907903293488104375444898229262560891387550742989,27436647353390178829863349312410524427364067832026311780438090531680664254006941352718117205693228988250666460522312800254441,339104281846245871572390106655641616203813160576269749185989223294981385721850717327902240256483335445787735228178384807116919655829605360320804978945455380451286956539,743664707891111945329026333152848543624229214495919770424172432116805059835474666771613296973950979521023]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7411292289710057276560181293622133626951542974218974073363776633997985988202219739357307982668005843083964878481015056620919301151085624162109214392478057759958746467802422640139747238009427647467539966298726445980566662743012291045349591536349624492014551056940548542649509761741424474840117870747066352913128429456468429719077423126901743500544214948556040095205141719370746220198470516658819912477676813465695364505383805090270769317658320577251994449729041115077579326213349798920035558860220810996269559814397773392069854027275920002939136793216907813954787199600932006576821159382328344680138932560983913719945967437544292270950617013780926003044496334327844663538804283164960110903250538741877835406685806558974794463650243519229863801313847981642223235122815824207730855406483181993627617913331289215720913092692358103635435154697390310911180692981813450888669124827832353705436279651099541780760091147924580654204650806678369902072303587466861321299994714044639549778127924068412083958648383175899765316548816648906956367100001900410285149447467173406582640414546106248063876380312356457063384874878351670985335664852237293224406269154786362268597300589497007496902863375792938857898447929850683648072605928579630724333577662161360667520243405815738921895666131713564450267355011804781447442487261648597867950046797844823873719862742932955925297577519508519170762697806988497596578772012237951221250221854724782545194059163545044934897479044695856834192961279782088157969780237170365981952416012097433544994106052982484583016707338177289290895039594286946358331310278448687769865958746513678494430396165735801697802354190499433862169765448233959691180289330237846360053933126548523303059365813722784440579878526965768044060730491218303020873552783514060279679594118067442602918097897832134928347039283618284542307372544812804778421561893986372628432853258311570537496396025409041610316691059010701398989210178412604845354865868411998867741943814011833415924483685413587790270398431068350175602905139106124836593719057556251651657049420896992502492287645263993198686554784036730349211973319850338881062922232635593252072060980447573983973432439950513950957267614645594659223714596893492222209955601605415702644561264804534634386161100124580685382731314069324480885150148300601239595918371265666312048525646981904314693707591719345373565828884826488668031957523881630465195502042228123804969420758519300227573039367365960343909853479649337137582711481857499100917413090803117279392508046202231812186627480748525783388241719983951639113977952214984545843882705941871974796082669353422340149427077703431390172687772618315537825746092449242169059046871330723517595062680103302943869819036729505522553304754462527621079441275150290623501520591312431266069419389284494259935546953875803692921620547404066689993716693401660529065454195666379867662018026245035221052093417739405188803422929306282096829504071209432944524595101817414737754644990243840190586037085451910084030131963549287403299620462570308179714582085434693536107154573474156063666887342975760391136251486934377155157722825640610592589998)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [568963797782527020451744142019414559443430021040712622451118450247791924753352551879173733731522700229265,303084592264995990082248828217066699498,1496454774608204464511978438566686694120649229806684705997785888045803,300372177047929279604693412241769424897884365244772001732597498617949277240044,19311102254584505124714181668846319,126335341695266613178024247624102922295358267486566125564127854213406247666478769590352624,126335341695266613178024247624102922295358267486566125565669317343283774618698760688089841,6228783313294052228976031019223134854970154589326823406322,1034939119167624104201625513618847748972673213522349560661519283959285195753668878660718934872,8478221264221176587504637022508246134321765804032319768934990499381291017732654458383374567455687,38182514126307279068858456858389615649834210316115283685870461474833718664811639603620686996222520136815907814399]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3739565745784331708240890337609853980356561760593231358484428566602321999547622515375621347177816736791131231129084027610859878119227480366536934559268837893738365188195488516136050776876783312654630713035098040142316007911232372549792126898138737491152845501756869972705921572581048872283763360022178433610439331996751085491572715944837726964917173409284016777918328679337921354531927127222694252799603246959284942441430504166896595648887701318697988556178471917896311425409725493241472121184763961011219481549640133948068618639988920026402452957775338098551723365452174752937948974329440567679705674821502530745530877699918183527659136782744023411275504792895130749039958038468410349235711455205857758254255669650509396558197356048050623542831475151808053154529707610854397874512708440247101544990112092606449227611488882458991702368218145388930431485289153481580928181144619783219699669515532564462962262592320858132891070672212020253199665441839856624553585117401388279819938072451577466902251510331707130771169721262094398758200558129238195488341883760080640340022405089342200909975076471513885611995159263972121029878698491049082393461942543932789071016025717798318659236625641667628419368067184973821781139300642958470375340921234496533083290705430898953219435793759671557915779001558680526894247053475635816690692117904080943120584948227316471213383650423402395523845651727121227325084506951260084681189150030491208166275988061877135439938722830579584291784178749910567429832222280758371732281110922310189203101539811588691799469846497529263499419608199351084916057884635553901660270073508600869018511978584768040457029480464307793702564050881052277370462596159005431133704722853878245033196359633546214040241036554560077361001372228004379209574490029225699494795565632892659426598390256841269815410185186710361045365302322480719274873590581763420401586359206504979315240814782493966294566747231766974613760141190749799804205922598899119967849254731164458981154716204807906637509739858097402973309898717950125140243051307067002929511991030465264390591425561000996268537697242522013988836888896932290489658550164537240494569624621311087548228702294624480941391306608594456279358410407238415802692938623819096108213625279489980835255439691782678857161716870326412019976073069850621308171663820076651522076565005754369895402202769363454476717022012528550111577430659966998070692536317576037119389053881911019608159271729545594292843447945695426616434662633182266724215284428037944112454396346231325145955837154949816594722440906871527265957837381943194116886151777068116339043650942648139492642756635529436465731139277339077660042898544553006769042359268324171688408277885968788665373202906734088442846117532959632550842025011442011756016384497205585131605209840080139181252909493173050095436464)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [168831509619130825834760731664111123821,15421794640535475241458038040051626256757601011543716499477787798998764055928493948285,1607417235671452225333989286804327090411918511132753278,126335341695266613178024247624102922253452265619366331709449626447727169899885828725915125,8478221264221176661619716207565600759583795671207426035533921182904226739035020907973197680459259,921984662185317047468799735984763703811469077750398461,2075224030846532261463455221093351724171273621833742367632779469267996049521360383]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 611946312654264558658133242496013112226428416943790241729109388870297134165750641138684646133985022407278507976336374212546066909981657291031859124147809689182271331049898386642735155299002068694748154336645849032788113094399225119275708688791622133740270375629433600813402925983228631365813632208660193853296757298472454695323464368483342200065174816314120535955665949702324695849225486124971848674355942925776984211150176849035822404354890882370490997665905069588476291299184805304489677750058046567561870026937214431933387038645388546790250202329510064651406818533861433831446171179915493007728102239202264114088519539208432914735347655459692931445854798572259974135778739037426896695092402989832047731379546118763677709641334617078145692756317267327863743716642276622334872722985949375190623467036778170175004422037597163494011148098859909003045520684303606291355091430307437247408552100302605394717666151212035754369790849688208811701286252139230969757318951452317460938810236582709749865411212465734878988210094097934904197697255980498223602213781871167122323847715008733640014052593614634797757837411837131907840625130007203479886477170287385281675060793760888685633462380303841515072239121474472728775026816919696082220704020980766200560638114980003688198252202499128926808030961826177585044709363320758809741685279090345961514189006590898235867418751354727021180474396363873877919222297849603425644688661743330652268918489357820847536803933510359469366946135188028197427851488088297778720319516645648197965453481645173504014003805257629634004908751545798491375818846245896342089102648405845264989551881940669425303372788490813239302143728708057301446322437995899815996359725835575113243385628316960722670804416958670817115946175557667582500868935286814657356855041627788056178261425796225781220353478599509462205131471822482786170160335389763243611049892568743547588873075448038439280146471254935336882890829452498743324313912417828041622374424997684554853498955571475388327186383245517781989770479732917546359511441775962707624462749988605847134974893395404811173046773358464680819058213966999024704258272812268477691066269259949074989270291153234026931274362712915251756740360545929361829002766110950147683627707696121583780019178282997028702871553271414641297501323530312766463032393368194940088368578317260954419379455636348905303003350732638913597278914807697099929629591148350624100459892134157353890812876482278223708505617754448867829021259309682997442947980670944005824734983280243173355959024301226654152533464884552782591375003204296057161755808384549606446201044382552093760337009092100791750491929440026241102851091695855964744164577595918677218566307153576272955857781986056561247783184881163289939634725472560895935916715669366580911539280572459525138139958267378)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15421794640535475241458038040051626251642122257092706613351612243766094907961254198990,2528961805425356484154414609577049640037202064069137289311480848031825194960740217986110703698202893600677198903943921049771761057747,15421794640535475241458038040051626251642122267989053108798460111895053284609378861016,126335341695266617926681875104524011772507255671981265262177218099101970605495774750031871]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 20025759268819227223604699643980674506742127596698012145397393724141278835594856679477928690357683214751903866793593086545999389245352705964629921547663212364115383086017086629033302091887443540076132787044028855848580519467301906287561291695003339321323308458184386770479021242960349926276207454005068931093454087763932342527461929360510682690379632197502563069717157414307724894683617132156778773329460117528018785350459829742938321086742853461825526528693854403373819031406584512806661215735799613121204957328528105641927455445360286814931922103187828744635083772108487015667139222251988482866440918140840481496463563140878398299323196230459625964069043822283874322603901243104849051296071540779007007885634556779624171855104548468325081018298847857205072711813780558743493012473233717682035565581453921407073825593397026412644281749855589365966661224685975816754691648091871896780869908864320343298410429428757929437058459767052575334037476840434291677487121314878157334914779208791365096435855521297541724768645764193707652053824317814200058151764281078646907502687777742776569363396612869542333436150385473539984499315581951886571162306976179875410706231301026381641716292444204466101031743574105748272760438929490121528433637899637225360171568772819274277087986042596255262764813464602212867079313428541662665179722643316564102322132734170619536711946068169771175560574621598913315970278016387644378835753410454377466770026357801539933950650762615352314548281330997893370427324773458439070239437481701878828140976445164596462735232292681084564223886529497895656795402544628960992252962297874819754030575248202584510451796569949264496571995214584503522356031379207436878861770689049158210205316348655476446478700595411395811910405964743592499514535455052218525999184655713799711683345683576018840636096406244824767541145845550000697299628359662234435915846974773210685202629737560997881460575880774348017572445740946175614918604647651128616341080061919387553367276313692991859114310484631197010903190400964852563154410618501506173146934547449607660244631441054899367661366592727193441009021416199545293857544768060301484252620962331473218863804128274500181004366780508879037674836342217135502123786179247115612292889350568368481868003066194891827940726369394184520744264576715708856465829902996370696261847840706081083030017236522520389480242207157269269189374083267441718703734409456951815091055365428318603649999020822431931387987160396530016254776573415392249328377638421677427205966713466649865062491926792646920185657162833497902011392153169240566986637287127437031669211640230326844344457439533823596008061267939307165271612769113659757988432149124800633692196436336895725928822018662398725664958318908831444236117424658067069616183541205726220907192205)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1882543291080990630060795659185989532671157502085457085047656391708093572041523660]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 461 s24 16384 (Replay.Compact.unpack 461 16384 5050588897133014082785714287890909874946654204180423816466359467797908546890568845984344776149283622339927322139219357077731912795134742303555240527911010427025614104108030598380509047550721728010136554675368501184978069127608973416586604156882023843575945957334512640278674553736744742598674328838631475937287898717258114102856173697171354162425222567291377223547638684082555057750578648853470175994422802154093648936255540352551433035570476052856412605194487922067931024890098462483555626331149212991109637937831823734042474335717048145196797456936248684419052884027898187318689578818671729569794551950631144207368812009251043085798117095169136051254183003276079037704422672986152447558512823683702436964572839203267712040923150299559612505370557941539780165134959782619668083001994771336484831129444273216421987323995771672836445849999371209604267101954973866240399152859739555671781709690397278564476064210824840751842011909489676792666431614221810276210294102418733863719822829125893785589332436190076016695361775182223037955832419427953856205947477496938699807124446632877368563578650921155095595697066684653655430810675867111988437681849302499712041635396734742911996001308111029292833495935462367874982242339254504637988835486911319195993778755237103544716008536089825273078342448724178793762333552138221027521574637864290046843424278481698179759363566234680652713287871167977507629355447112589499242049348155478075353950049393498480602910658687864871077652854050173721563787877984619939510023731839216572688739698144277746106733112216589471844679357031437695724689737120642411580086616032071654851224095616546849185073300397135390997266122182866723360043764852409545146198983623347857563467328641050359032333695443879886837991984385647723958842177792077994449626945304590752724143481925198007472158703801470992091646979366597779088534856765214417197433176719218027714162426525595436721296489486687596215994322068483375670792366611984628403702903719939360754803911199902131491141472880264560791366643806656556552444750813492137553205100397052099001304265573836129201105522087883958115909843312800122377802011290769746702483659228804510646929710232099729825992184222752207090846472681916003197152386814282344795410838832705051103699449649604002804287465511429774453091073755212150443676794391173028412543479094422788883961917357142614294767940110512288162999612759942555274160738428015297227675538488935223008017038241522606998953054309440656649727246445)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838162258019688463924754344877723308875794306052919255804621714092195848 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16844
  rw [show get s25 16844 = 33018838162258019688463924754344877723308875794306052919255804621714092195848 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838162258019688463924754344877723308875794306052919255804621714092195848)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838162258019688463924754344877723308875794306052919255804621714092195848 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838162258019688463924754344877723308875794306052919255804621714092195848 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=55 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b124 b125 b127

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72019286728707)) (.fork (leaf 72019286745091) (.fork (leaf 4334095) (leaf 21441483431939)))) (.fork (.fork (leaf 39034206347267) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 42334217707533) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4342031) (leaf 44532435656713))) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (.fork (leaf 84114854322185) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 53332286906393) (.fork (leaf 85214097530899) (leaf 85218258280467))) (.fork (leaf 35736342749201) (.fork (leaf 35736342700049) (leaf 53328528744465))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 29140078370853) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 4358439))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374823) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 99513654517813) (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 35738222010401) (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4292929))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4276549) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070))) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4342087))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391239) (leaf 44535120453701)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500640329) (leaf 4391241)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))) (.fork (.fork (leaf 4309325) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)) (.fork (leaf 4260177) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327672045637) (leaf 841863304062539150880236142612))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4292957) (leaf 53332690001999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018385) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 66527500754985))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 891386950410734484999266664520) (leaf 70926621089897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227433) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 911196409186092209084383756336) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 68727597867123) (leaf 66528306159701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468000559156) (leaf 4276597))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 137997233135739) (.fork (leaf 137997233119347) (leaf 137997233119339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119323) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227999) (leaf 69826438225983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 970605443289473469417939566600))) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))) (.fork (leaf 4522389) (.fork (leaf 87421443301511) (leaf 100615985504407))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 101717107744919) (leaf 4456855)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 88520954929289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349897) (leaf 119309428072601)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123705863938193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 129204361732267) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 131403384938639) (leaf 131404458745999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 101717107974323) (leaf 134702322573461))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 135802505322647))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))) (.fork (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4555191))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 4424133) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4587975))) (.fork (leaf 128106595147973) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4424149) (leaf 4473301))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518))) (.fork (leaf 123710025179351) (.fork (leaf 4587991) (leaf 123709622509781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 121510733373595))) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229)))) (.fork (.fork (leaf 4440541) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4587999) (.fork (leaf 141302345490653) (leaf 123710025212065)))) (.fork (.fork (leaf 141302345490593) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 139104664576213))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 1242968575345848894931856703606) (leaf 4522487))) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 136905775456473))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481663099) (leaf 138004481400955)) (.fork (leaf 141304224768245) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 8 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 99516070404121))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998977949721) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 138003138699351) (.fork (leaf 9664815120) (leaf 155659))) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12214951990))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 0 (by decide))⟩⟩,⟨(jointC h 4 1 8 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (leaf 9663832080) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 98965710602256))))) :=
  ⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 131951059927056))) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 286739))))) :=
  ⟨⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335315) (leaf 11274616851)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12885426195)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))))) :=
  ⟨⟨⟨(jointC h 8 0 16 1 (by decide)),(jointC h 8 0 19 0 (by decide))⟩,⟨(jointC h 8 0 25 0 (by decide)),⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 32 0 (by decide)),(jointC h 8 0 32 1 (by decide))⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩,⟨(jointC h 8 0 47 0 (by decide)),⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) :=
  ⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356))))) :=
  ⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 47 0 (by decide)),⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 13087801408) (leaf 109964048269376))))) :=
  ⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 16107724912))))) :=
  ⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 123158724870216) (leaf 131954818023496)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 138552290541646))))) :=
  ⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 131956428636256) (leaf 136354475212896))))) :=
  ⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2891915)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3940491))))) :=
  ⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 4 1 61 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925100048) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971))) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2547731))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩,⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2727955) (.fork (leaf 2793491) (leaf 2809875)))) (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 3121171) (leaf 3285011))))) :=
  ⟨⟨⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩,⟨(endpointC h 8 0 37 0 (by decide)),⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350547) (leaf 3530771)) (.fork (leaf 3579923) (.fork (leaf 3596307) (leaf 3678227)))) (.fork (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3792915))) (.fork (leaf 3842067) (.fork (leaf 3940371) (leaf 4071443))))) :=
  ⟨⟨⟨(endpointC h 8 0 11 1 (by decide)),(endpointC h 8 0 22 1 (by decide))⟩,⟨(endpointC h 8 0 25 1 (by decide)),⟨(endpointC h 8 0 26 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 35 1 (by decide)),⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 38 1 (by decide))⟩⟩,⟨(endpointC h 8 0 41 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629795)))) (.fork (.fork (leaf 2810019) (leaf 2891939)) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155))))) :=
  ⟨⟨⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 42 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350691) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (.fork (leaf 3842211) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123))))) :=
  ⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 22482845736)))) (.fork (.fork (leaf 23019716648) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))))) :=
  ⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26240942120) (leaf 26912030760)) (.fork (leaf 27448901672) (.fork (leaf 27717337128) (leaf 28925296680)))) (.fork (.fork (leaf 29327949864) (.fork (leaf 29462167592) (leaf 30133256232))) (.fork (leaf 30670127144) (.fork (leaf 31072780328) (leaf 31475433512))))) :=
  ⟨⟨⟨(endpointC h 19 0 2 1 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 11 1 (by decide)),⟨(endpointC h 19 0 13 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨(endpointC h 19 0 35 1 (by decide)),⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31609651240) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34159788072) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))))) :=
  ⟨⟨⟨(endpointC h 19 0 42 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448999988) (leaf 28925394996)) (.fork (leaf 29462265908) (.fork (leaf 31072878644) (leaf 31475531828)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (leaf 19932823606) (.fork (leaf 22348742710) (leaf 23690919990))))) :=
  ⟨⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 26 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (.fork (leaf 26106839094) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30670241846) (leaf 31072895030))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 1 1 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800)))) (.fork (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 22348824640))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))) :=
  ⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776)))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159984704) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2891971)))) (.fork (.fork (leaf 3023043) (.fork (leaf 3350723) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 21543583816) (.fork (leaf 25301680200) (leaf 32281002056))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22348988500) (.fork (leaf 23691165780) (leaf 24764907604)))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 29328310356) (leaf 29462528084))))) :=
  ⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 37 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 23691182166))) (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 29328326742))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 34160164950) (.fork (leaf 18322554976) (leaf 21543780448)))) (.fork (.fork (leaf 22349086816) (leaf 24765005920)) (.fork (leaf 27449360480) (.fork (leaf 29328408672) (leaf 31475892320))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 37 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 27449491568) (.fork (leaf 30670717040) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 18322751608) (leaf 19933364344)))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26241597560) (.fork (leaf 26912686200) (leaf 27449557112))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 2 1 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27717992568) (leaf 29328605304)) (.fork (leaf 29462823032) (.fork (leaf 30670782584) (leaf 31073435768)))) (.fork (.fork (leaf 31476088952) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 19933397116))))) :=
  ⟨⟨⟨(endpointC h 59 0 13 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 41 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 23020404860) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26107412604) (.fork (leaf 26241630332) (leaf 26912718972))))) :=
  ⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 1 1 (by decide)),⟨(endpointC h 61 0 2 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72019286728707)) (.fork (leaf 72019286745091) (.fork (leaf 4334095) (leaf 21441483431939)))) (.fork (.fork (leaf 39034206347267) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 42334217707533) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (.fork (leaf 4342031) (leaf 44532435656713))) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (.fork (leaf 84114854322185) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 53332286906393) (.fork (leaf 85214097530899) (leaf 85218258280467))) (.fork (leaf 35736342749201) (.fork (leaf 35736342700049) (leaf 53328528744465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 29140078370853) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (leaf 4374823) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 99513654517813) (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 35738222010401) (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4276549) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 807196751205662006868798095366) (leaf 807196751205625974773244248070))) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4342087)))))) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 44535120453701)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (leaf 66527500640329) (leaf 4391241)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))) (.fork (.fork (leaf 4309325) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)) (.fork (leaf 4260177) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327672045637) (leaf 841863304062539150880236142612))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 4292957) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 70927023611999) (.fork (leaf 53332690018385) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 66527500754985)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 891386950410734484999266664520) (leaf 70926621089897))))) (.fork (.fork (.fork (leaf 4227433) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 59930564993069) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 62129856913489) (.fork (leaf 911196409186092209084383756336) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 68727597867123) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468000559156) (leaf 4276597))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631)))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 137997233135739) (.fork (leaf 137997233119347) (leaf 137997233119339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663423) (.fork (leaf 69826975227999) (leaf 69826438225983))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 970605443289473469417939566600))) (.fork (leaf 88520954880137) (.fork (leaf 4456841) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4473237))) (.fork (leaf 4522389) (.fork (leaf 87421443301511) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 101717107744919) (leaf 4456855)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 88520954929289))))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349897) (leaf 119309428072601)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397517)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 129204361732267) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 131403384938639) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (leaf 4489647) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 101717107974323) (leaf 134702322573461))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)))) (.fork (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 4555191))) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015642808479)) (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)))) (.fork (.fork (leaf 4424133) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4587975))) (.fork (leaf 128106595147973) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4424149) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518))) (.fork (leaf 123710025179351) (.fork (leaf 4587991) (leaf 123709622509781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 121510733373595))) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229)))) (.fork (.fork (leaf 4440541) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4587999) (.fork (leaf 141302345490653) (leaf 123710025212065)))) (.fork (.fork (leaf 141302345490593) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))) (.fork (leaf 4588001) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 139104664576213))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238015001726190974494014079092))))) (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4473333)) (.fork (leaf 4588021) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 1242968575345848894931856703606) (leaf 4522487))) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 136905775456473)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481663099) (leaf 138004481400955)) (.fork (leaf 141304224768245) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)))) (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1204243) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 99516070404121))))) (.fork (.fork (.fork (leaf 137998977949721) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 138003138699351) (.fork (leaf 9664815120) (leaf 155659))) (.fork (leaf 1138707) (.fork (leaf 11275427880) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (leaf 9663832080) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 131951059927056))) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 11274616851)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12885426195)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (leaf 138549740404776) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 13087801408) (leaf 109964048269376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 123158724870216) (leaf 131954818023496)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 116562057658446))) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 138552290541646)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2891915)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3743883) (leaf 3940491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 4169867) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040))))) (.fork (.fork (.fork (leaf 28925100048) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 34159591440) (.fork (leaf 2236435) (leaf 2301971))) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2547731)))))) (.fork (.fork (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2727955) (.fork (leaf 2793491) (leaf 2809875)))) (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 3121171) (leaf 3285011))))) (.fork (.fork (.fork (leaf 3350547) (leaf 3530771)) (.fork (leaf 3579923) (.fork (leaf 3596307) (leaf 3678227)))) (.fork (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3792915))) (.fork (leaf 3842067) (.fork (leaf 3940371) (leaf 4071443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2629795)))) (.fork (.fork (leaf 2810019) (leaf 2891939)) (.fork (leaf 3023011) (.fork (leaf 3088547) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678371)))) (.fork (.fork (leaf 3743907) (.fork (leaf 3842211) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4137123)))))) (.fork (.fork (.fork (.fork (leaf 4169891) (leaf 18322096168)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 22482845736)))) (.fork (.fork (leaf 23019716648) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))))) (.fork (.fork (.fork (leaf 26240942120) (leaf 26912030760)) (.fork (leaf 27448901672) (.fork (leaf 27717337128) (leaf 28925296680)))) (.fork (.fork (leaf 29327949864) (.fork (leaf 29462167592) (leaf 30133256232))) (.fork (leaf 30670127144) (.fork (leaf 31072780328) (leaf 31475433512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31609651240) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34159788072) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 27448999988) (leaf 28925394996)) (.fork (leaf 29462265908) (.fork (leaf 31072878644) (leaf 31475531828)))) (.fork (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 34159886388))) (.fork (leaf 19932823606) (.fork (leaf 22348742710) (leaf 23690919990)))))) (.fork (.fork (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 25569968182) (.fork (leaf 26106839094) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30670241846) (leaf 31072895030))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800)))) (.fork (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 22348824640))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776)))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248))))) (.fork (.fork (.fork (leaf 34159984704) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2891971)))) (.fork (.fork (leaf 3023043) (.fork (leaf 3350723) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 21543583816) (.fork (leaf 25301680200) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 34160050248)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 33354793038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22348988500) (.fork (leaf 23691165780) (leaf 24764907604)))) (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 29328310356) (leaf 29462528084))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 23691182166))) (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 29328326742)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 34160164950) (.fork (leaf 18322554976) (leaf 21543780448)))) (.fork (.fork (leaf 22349086816) (leaf 24765005920)) (.fork (leaf 27449360480) (.fork (leaf 29328408672) (leaf 31475892320))))) (.fork (.fork (.fork (leaf 33891811424) (leaf 34160246880)) (.fork (leaf 19933298800) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 27449491568) (.fork (leaf 30670717040) (leaf 31476023408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 18322751608) (leaf 19933364344)))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26241597560) (.fork (leaf 26912686200) (leaf 27449557112))))) (.fork (.fork (.fork (leaf 27717992568) (leaf 29328605304)) (.fork (leaf 29462823032) (.fork (leaf 30670782584) (leaf 31073435768)))) (.fork (.fork (leaf 31476088952) (.fork (leaf 32281395320) (leaf 33355137144))) (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 19933397116)))))) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 23020404860) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26107412604) (.fork (leaf 26241630332) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559108,36348583872420101510567642270797831,249914984625695158228834904699001540617,337644439144631823594504201035474407436,26611551472501694385986224773140494,36348583872420101510567642270568463,305741587804228498985678562294759821328,252573765106094788093570493781053444114,252573765106094788093570478387890655251,252573765106100831984798803976665862167,3763488851832612090560235606045,4536095224758256227553485590558,36348583891762914624401709066096673,329669314529127012267222960764056244259,334986226631124635566015799560618381348,249914984625695158228618696732784168997,2177945403340812686520137377560824216293416,38944762046103104174287087970193452,252573765581478272060221599536183152689,4753999269073820604872522731570,180786691055414826934773596026428461107,3169205089899514502266808700980,334986226631124635566015735788138663991,140940972089,101211738170,145237708859,110339657789,2439314167801031911181859215795346656301120,297766625527204496884829708158133866561,337644439194149424428049649083057311812,337644682622688424010962916457897136197,41216362200273177183272971102195783,337644682622678749505226878858565652555,271179793743935201530920368754601496652,147387617357,111951056975,149531234385,129667010642,28558900526093217473228474466439251,146314006612,149533528149,136650199127,212692057483959033993285391561339703384,212692057414605377573633345066795798617,310722272073888647323062364,129667797086,146311647327,334985983202574757716887362800646361184,334986226591504509679515277860334735457,142013272162,2341313509524280525211505065759794387161189,3288099321908733349556975439976,3723878398533872701730916634731,30506011848043778176203174583111789,3268289863133344097525284802670,304677643984648196863725680,28337441763843861024882,28558900489821458316007685877665908,37929982867170267762809,303083537579696611855188474320744878202,249914984615784383621548223609961156732,249914984615784381850534671952799076478,212692057929625910616795628322530791552,329668097554835392535778668967513034881,233962301564951795799709967101868380291,233962301564954213651349200758264303748,39674790119581311752153971198857350,3169281252668872079474821173383,25962752021863400093065534578921610,212692057335377215059369014069516308620,265862232723678546680097515606527971474,265862232723678548598829126245079847059,196739374353883778023159022993400926356,265862476172014914599720371987679809685,26936109646286007343011323707789462,43162096766047774152942870219264151,271180036964453118732863071963556090008,24989711368122979023220606944546970,180786690857339584946068513693184037019,144701558940,1426203646406453473859202191518,244597423595527731132124822060070867103,24989711405599679323150328854581408,1687966048854480099623108216665793750470820,204715716399240931660975290657521897637,35537218121318102535912649942208686,2384862337841872043820618311883674622726319,119644556286174483091781704285918695605,271179793743935201531046476141237637303,30830530399284353119650688324735160,252567355894381476621443718037472710842,2376999633872701353405465596092,19472826683277828616282529069633726,8564493512351015825575549011590100192613470406,122967626552943814532454370576429584593,41216362200273177273388948142854356,680645157003954880430770653392777815101657,222468621116504702110503135,233346445348441851943293155,1782706200384914396352170004712,21252396712514193821929,20528096407643870416335508832096495,32778473683437399161717882312298736,32940752769725387914361492013158641,33265310942300775141890164678824178,31317961906845500442008207579779315,37808808416700183469757949964554484,92451085595566176916323892144668652374507449848054,165503895973635042985408091934221766911,1782712243390789063004150403329,14766852084827947504147050811986182,3723878398533908730527130325257,93547390294867470879470130065559219363692431905040,2486055639811993636883653038354,137589296963963814097795986336873287963,24793595096327843844380,1916619181397263761677444477648916854706462,2545508197900856370166179139872,25151990491887668129863527463325986,265862476172014914599720371986606068003,1377582666014979777215499101048174708625724,16877015066798867961951534610649407,337644439194159098196006006725696950599,16633309200216116923939031114944841,329669314529127012267078777397937967434,36749247195021419581771,334986226591504507318584238012697940388,334986226591504507170451836862151266725,6106001066721700481597813959285329751248627523399421366719,165508926308408199436049346892853776838,17363000510473306802512033401115081,36750364153705610711498,319035490681676628510171989515533554143,3383883085574733713328013266012005031372836905111957965657898771124705,170161387127468197005835008233360101863,2817270710981985159032783972928765284647833326995383288475462391401017493192018716325934852309280112144399632422443532873063465062911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17273044012918381268272782403095605148030236728607234266337276517870263199701582315620901949357225268251522652342900406126417880760459273219115688405964434050497093040305756255391589215177453153402424848526011107328433148655739854011155847517351194369610963859526611912392726591913280218749298793688359957746740358363450161852216634572672244444759350867000439060803933594847957865297107812850888254619911747731882058752055033994167588006926507503607469912883611649176812705956966547671808182972685488809656900318158195141991343095084805710905411149348946114490195481084201121816729322428152025324150523776627619125473512302379456304506374575630427311484872028099223143724124116656397570351926201929969642950583685983948929255156658779282292603165001566221054867919659263301371594278110383976726485415449751398869127636304499053617813440671792079491652725320299383828202454570005607947278294544717768049561403721672569831355491000171340115921886409221140344635314318179639500620815220008230573749277722449752994399370855993064742219696680227129448092692724623362605320351035281975456546027943195657103937720586206947699408885548325704300904014726892155766178478895740723232630424526415625113201411146284330397990024150645787783841953791787681358871774998091024096628350732933792580517888859920618483991317412227035370970583627440465527945067218169409670295565562413310824681983648861051654490062612674139354545039015105947928155532656543356886019589418821628671185128847000156012427152982692752380199421205090070455768781536824839116104969069513151829922053773667063941668608686660566897430225361574237603806952690521700218320556200888470208012789556650056240196054429736130992769969984319667139870261144074680520655190157488264229754970028930067156592892221919891462946796715881570421636506681246999514388069538066972431718432752936242234126448046399804919400752236506474609467781126299799616065033077046716466251255622886219524873076709555255504038593133175123099586489208707952972864065016538935593776452542235581592234606227432200748942755468136158588187833033533913896198275106793795842205269176026791406252881000381824092083323357214444978419033524623713851180535459990983326877195253507703257228917888075551668877908081425137260741332644180588921928611122413523550001555442098244182212281843848243611691577486226450812280945502312811588756430500685250499411049085313641603566195328831757455051474475470751566663406065160666321547964689892832948850069875081869474264830604251044795594783941997946802244512347773448888158786857244907139042474462419569690498457198078360866425261176453926633221308446902640085559674587987654217642273668695904324801975935061644717131863460131522596481220403092687159465573004176826702431835839002266326304530909497435453299875772017258990399849837623446409759346497888098444364100433709375831590832912377843928996894996190685161727783237795075458936248925381199907083613236547790604508607404336299931482314930632086877530896360247891458760988496015990378299138470305280655629528184673615156733097222066207132405918374699949740214412541666958974377542560895263762060682037807739636530049005781486666858964352454159610212300617545631040035752358950707617186277464890914073763525017524532154894703224540568137858333833174025296182578783490547908673005363572941264271722684102654155855710932569894)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [165508926308408199435779130915211547160,297767842154862020708585894520412967482,165508926308408199435995303697325331005,30107680650190725419589,1802583359596551916773294838350,29856945013238511299349896722158170,6155247451748783429618458263384119512976010809127748080222,212690516010896621932307325074059301484,37189807122654071198317,25962722349988821341376621411570302,50423787124726033855434410093642707090194032595670473434567349,170161386562903466761131808088163717857,20203706546543952426349813718684389,311059148824479106846075963685976281887,5934523216631897545218722287661325828012691576040091915063,138792768312,3383883084168540318969989251086161471214609338537494616812116974342980,244597423605431250413191978365706736454,3383883084168540318969989251086161471214609356673153032649811335156569,265862395022569459364472591800288678746,159523992803390121898650686741306413921,1377628530059928858928513510789192173589348,265862232723678548598829143839681811338,136260231247278485135746581094256350095,228898021560144034855699166160213192660528126077166371767840839727188243747730,228898022139832253738014713541665744020379722994502615862295117566355716543425,222464489045832191170941893,32454242362093741088905258800255981,3235530963648339791317719611901902834545330048030264937095433629996022,1206051136008155913026344450674079562294003975197332928599365303959598444260593113036075668479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1649392765319354434123896588914991149189208699445125944449521120626180482817784251696861039120802093684611730492034469178186690211748397187822178765340432280725170594994726848881412748277110624637128179866516870929903391371131000990812254363522866269845318885218268526360877351258238494301628921493483687726422044782267887106089512283646437354713739353764741708056987751962161989629499114629638328143153644309481289116280657256371765818351160521441535665584830485982832099440856075042289337820851578020815656044928339612336810601542018441610504935920608251292781077108728792415358634013727460595860562174023376365731378000116758464630067427492238381177068379234095329336688208852981669314275446635807828435807555479522385001384571003649494341467996270505837205505530325656807447417633114494361198082569503066537807513595719429234744404611758975148098044093683789941490159070308889007070412657644535457129901084310351753021104410577918841565249581775423603311700898282868688524582207773054390452382311265689810576876567271082695621243695145347102727441234746418960680930081835518658025191676890370787169885795914444197980784446014562340625199155197029465666001842479197187848258942157545591013518768935526535353689819951531969487279189385773258134110614876232150433966159805177649461902388548009107359245941467533225545187614319467838240744162341858975457156942225035228480726738556020001162100575541592651222702753988488950603861016644560228439169480058820796572150080348586617642870445220078469875727418351209977168272630879957925038800337128500799193616464582033373766737529302931958684672127854572842047673692553293479681955988185474318155481990687705508626768061021465405938476586658468948512567065354711276211644158071735965257450924210459145314327677718524011571594008029635059184251049949821287446915514826958334254595382080225824228937958827052332500006911436390746669378621095779476368758779970651057182027873323347830290644877849603976475532922750564687770628963967565595651817874219117053647257716607301937770299177363397305354930376879905973998451585352261422714439506607514583675977088483772996759098007111766929126709104223698547595528191099405231410321123627179586001285169155317114832212212838923097504722674974476183702206692398649255562432370897571128910196963181684919817199324858891713713585528460900855312581264562840473930110105856157988968729710461063152965568504684643028076428804480832890769008798770613527210378346607384284969404584974603517903418140750907612887545840496138332025435373482728817866149139731362861927980400049716569354782475734952268289727943673216948825337348877924770571341377855339345108788874051248460574363884915835654123003823856307549368729809704622301043567876045289145415783812971231364077181634566922829766486972582181142560465872280776323275220953975065963916117316244444803580449698000947100)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [14605048363887233698891799113864408,165503896270876055057247305765144859866,37193157945933307679963,2911758290802637286683556648156,2341300877963929563555027474510490168104157,4575694797429831507103958144232,319032975336058724851748547628803036393,38944454997077333360948870497735915,170826000966830580864797977427988550895,29856974723800044570451421764785393,24794604008202322941170,25962752089563983969351706162402549,271180767438245461506337321580575331575,1312278362197861317354473556595408277443846,17363000514100084261355920925234440,41216362196644038415075866221909257,550801974758367244668468641047492573866589324730537230,186099059372715415875793672038934680847,225985959678009861941595997354538440077,225985959727527463070199269778606626191,124842764724104742112534202535417312413159591794735905641000777142788860590960717076731360,19472380995848433136927741145880034,1860289494181591463737028612661347563697184844919379620728230311944497274497897955,88431287059663199561875595973254363853903456998885,271179956122054270383555546618413192678,4912455596463784758257670165992,87697904442681603101233646321676927364270345786862,1132593318725859815472589778098065070626287,227086119895213801725711500569012153771629009389572697934068299596231937725942,1860289494181604947002375957666385699685703430648556689023920393787526733635884540,1782836765701760479196711327229,25962682735907564155164629111150079]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 126286632387459329176053450967475535892490214347422060216538432225574224570138194568553818463635058526940332930108352203922708683743070241523609542635017150970486205225979093024241227315792991220811556993417223112402782563038430475541308423425942400679116883453396831471136972037942167483991631330668605620570051172459272279206533530733564940612599456163595805878441902335824961800616535402667438542666801666709497837751396964122708864680606399998129269499760076871907604108644705012636244702275461282806227667946162983735383318859484687243271980792735756996363389585779376195149529232199582022881462678130800393192859807976367559483450744556391627783236473967059169425418274951862386452773403581554249626230854899567670348608518987442750100841605815039037580496363967708986047604001100978740866693516614662506113670519805462581798472535002041565805395777028207686223736098367724943094825212880149507839143760425541232084801176917609443174304271043205381785666743897664816602947966608720313678786357630202803172424008214771565544811196409887931606339320380900966148304258927542978713422239316727367909943965880372779742980979624909235820109055307046751485987360317169226774282049122327539562428177198220875918416196975015626927195027153627446104290777850510740175547038584806568043717238257200523510574266438739208237137381074335486573458585105359231653366802971687822292725714716260916980771385609690660830428825681436007836791802760976429974206921124322730794377218706689226928702253869231308026682093342494080384693422630047760842639781605360168229140577317572198452351505914077087539696842434468195979008527480311527335412081921045350179192014332165154957121341643771102142855850333489249758639373306051347823246116279929699227876853657454853385364317343180265270499088957381674147047497300766807313495159178053230986602379062746341440095622444610696613998236454069728202976407392934309431157383637535250342041680551873604976557784368692898309800968893236592454968863979252794672589655170126836108320093112742694359223344596810140951152822764020736011286322692969293975904402063069969902455423953994230304043143084913667173088124174981021412309703249834396311152996306072214983768536990208654076903711753579649566983014189512805275376690057009421945263556675455491456988811420759213239025496666909353138585009344314427281075170169170406721335466936976338041808173500576317418733680758318662423312101015768392815890013025224382889606238304329679806419419301037886406477887033308086501857961833046434940370861391983983711513536430469687077952188939699352735138772228470759168891414394143345730143266089793756020838066335575394504316114322632363088350614265836070769557912140980668141121429694829854886620940307245059339995600520988513397557962529916546276621003892893270834591976996964506069426042922288653989336684169004)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17200444091763938610147833189340674,4437082994599965164110731023882,19472380995848433136921143002371596,14605048363895055118379051963749905,36348465030176330186136438178846229,14766852084827504512073304140518935,2119506898693857807917482350110,2221506200552036980309000792616955120719394,1860289490868726249100756734019210825656445196048934508279853206822823947701163710,79660492936459243168279190775188774686678399424192,305741587853746100557093773290724792022,6155220518465949107287384942324437265020888227290256873182,1860289490979181158826207015291620843600645034982065087351731893198212632234006243,165503896122305115127541880032541644516,3451286243252828474736289010911439810493556961731467791472738987251519,289791500822561956476607493682885171044,1860309400585778874060072069553025002753494274145676581551669183977424548236728255,91720334820423636830583425765658039853989044525015,1043087263133766820298873787816406039953041503541395314743396711067276896795550525382377707500,1022715908541823931221270613673713669463971921656208961069200297130215319045417244837491611647]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7850672495810233829525814751654982977872544929388033134166646473546659170852568496919047131199356461182277409743499295502127803316880201027981243328186938551434249984153684513805378143032905501626484323080580072653003538604742022725358824069244127382812505213523949783097661480947988382015552986710902739051925454614372685705047099210993972700389774660474258262899122548227912149975034746771787718098809254033572385025478929530040833954778593817064537726107100718011116213744722555292663297254434687686468890428855109033123193235227873284577414074269371410800915643151233728158370757643164663393446065748785680338345328043983623298862181022901845544735046455152979499180184552365253909797251776211900918134827561875921516821564600008423560377777894436533751874063617751021929889094040859641724405652072248442278516344070515806958500272983806013016064808672669693446955417355413591914778976106950056123620540585472599682339773973995385609850259756268417282554285357814612204386759163492308390412853676001910233330459826908441993690955382413991975510193377489080034377980966879424680691884698878545089911226060574529872133306401981091164931193265556308225133434950539816444654877565292535043961516986870438427832813182436318724505817569774691647712879189522129490114740756191856139961839213546364876982709904481206072921260357740638593174958571784712455167138149057111018629255939608116505298044366732461621292356380054259744496394308300540055603103785642401946185781088603535205875274389173240287561363329328253343390084570343197353850333206373981539415112139173768804105372449979567429452919802919922569178475159174212989931259391107227676805107860685734179446583512381940217208556599752411756315812137145107076314844942024987101722784303123379247416917317749394415093412329418511633325478640794675639038108931153728539880447977273637325837833359649815856872016555383309637068373980918862709662156719679457357163536329198980389630669719546962657149677597691455617498268735488472635357003257211887532373262473282400131927593324351454421312024693097686355826302010751117518132164145530813979783603488002186830510175421406806671158650896803013394447759289495468305402800801637020967419583132927417426930404730216624550392402006694632637649655130576114365025543499642043336815277386744799356878093264522070830279565860203800718499188135632146131476608346904367368558687141277250449047760727477738091645341188210949009991536281334470739384702563784032133075183480247732131094802031531638993544072642025201687375125110405326989834990449168096394251988812875293646715396439892552881844441468988074968136606879133802969734100012254826249750258004369546399151891407095665514153679892890091775509625660244967314709276652284226383529508965363512793702881727101706872102839985650272571702504720068810309459822183970455228680073725874667069739585272649550327406832503504322483883071342311392866847587059530282820675065406)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27720770237027214194250594240161046797727765367010930689236079271701747796,38944762046103104066176506045405270,20203112319617323425769546481506391,1782836765701760479196711327887,27720770237037257606082041495470290534506611522975770480038410939296487574,149533595799,337644439194159096572332202881644894360,227088549606556396936086355617951514312825021132662477494668278482058300463265,27720770245267793401521057313011777626216503727769178938819652992605722810,311059879228909325849004238567654431017,8444846467283025042847782893056465734049482410524797190524044152171978644518537509245572889024829,1860309399812608043566192446207661359679718965382375654476516990077152298551843259,1860309398377004432625347717101813678476538163302610103958208564335229572711815616,1860309399812689008972832735979379320947742870659038551844036794796041535423093194,1860309399812608043566192446207661359679718965381969887425275223797562154764310999,311059148824479106845913790120268011992,15239654606883940573950321561780544856152203267654698773628513967306711062171929909743,212691164948988083178572911519149857266,3383883072518190443263743532517772139755791637302348448123392043882998,3876216212443087693673926694290704632991975096715551961006606151069484537503619583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3716546472647565843110599917833759774880388302952585980757165862465171123716380069912998351634016414910991922127232942764585866720342197457966224219237718504016096107480200855670551181672291375577051635545528840736763260203636279864144635792973745387278322716193031799305519566522127573622318382743874283331292163046833289305601288913677657117662111894796607192723455177159460605977581374918802297975116721267290713017999296054456054760776894944634988226354529899479608130462907049219340741957017373514161070898298026435077347032032804635752617321434346902548919090485315550451846896088817827792748911239448021088525278275635626773528528058145863096538799533829834151525340539896818791219924730411908406237562519093049113695291020796072858519739221087536911076488263453042217855819611065038944967298761873255447671593832630715937596091182561657372987515614654858453991157213445688932084194791633550551807769970756143665648076178935605695230964994047875520803725897359977269397536695673004230265369646487189753692388696777791935799628662463417594544676183694755591902605705328621699673437024785466440935670458037826502410570032683660507247010928483515772737227866801550402171764743147304372518041561622847962953468202273493088080710341435688165874600383165237195851304391136304427190999021741418302299712838310728908273778046896389422187991435630325923064625395007537800503599235050643499235501683304589190823100040177535619996839838829432168035544767681417314879124461479995585137428726465986740784398599621320938150397707850996715427573787047057920174274540831641312034346885811416919706829432593401386674418452140458977257629550114253489251695232226657293488510628161929361922236546585966762222735921650802771081830124499189748828580046366191628361977463146093568036512237261564399298332591457627485172625165511982137124317345567286608667252465954407557139282014700479206592991793651774084374048723104585918282768133870822155355805671059584852821865921425111913876351586821517556422202849063413847625512463864299848947761541066486592918680759310501595369799087362622508222578677660045961160801798888618214235253315848323391194814910979601085394904049283384510332434910833926059489880992388036358874926241237375109818367543235849327718010855474238470109537320377416252119868273040734366765131671059917200309211559963181180378286031217538704491308172055501972069686686564917546365034615509652809618406426534596268259435817175005014213025022395539252673265784894785296581446190174893890759958316800294760418052541193248377492835806559061562255800198515379738332558491728748902262893647702372182399325120732502399199314268232339178599270772902244345145567929178787524041752970422513555863214901402691985018309759811358258471926526229868688766734491918492050383240061793550519139496978185461519150812488019346368)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [227088549781812505318138726343708662070278194016353746017837764762495392782912,227087555755013347501636324739568673350139056630267343748820654571313967504061,227087555755021575426280080389547612561405246204286126149975321978256314440429,227087555755013347501636324739568673350139056630267303854268607288551202200318,15239587895255608055672051894407549518514906332494891143788560678726654920418933185286,25962752089563983807211123655056136,4952060006904763897976056322825,22068687848796335998934887491476235,35374632025900666463176820036082445,212692057483966287548203083734434749199,1436882652777240755006518861403308739207581226020248338,2504646385162247045344412018594736892189461,4575714140242945341170752363286,4912455596463820795857493039895,233954431920667086385933130382164007708,2177964678688214697677821434996383518563101,45191130075743243011988127459416862,329669314529127012267078770800868203295,44542568424457712653901311507503905,38944613459447729001544549563112228,212692057454248473050364196373801212710,41945152189828673927506035142105895,38133366589275718217158620500138795,334986226591504507170974256626002565932,24016036850396227171037260188621614,416363076617914997764791393537212502624982666956253239169484692271,37321971173552990790660860997409584,2693952182760441666778899553075,40242687689799242288995239051303734,291121134486348403863161126539186871095,44542092968426389558421815418264377,28558900526089675608296528441285437,30506011848043777671793419247852350,233954513109726621992815307437795220287,26611551472501694331934218119289664,4476666848432088471460024294209,29856974723799453788243500499114818,265862475864968302991017218532130724676,249905249059177049409469909313231002438,5031294213457524220588436396871,3486193907448872446047302982472,196739374353872897248060642359234534218,10170294181257344014546427426978271518142339919,33833218411203021913760687714835280,30506011848043777960030392468937554,38944454997077333451023074685098835,44217812128272677170821680373275477,32453915510862602248077773164026711,43486615319706200879726026239843160,44461201043516497215909047388707677,44785719597174923942692203409283934,45110475893359959425771834543512417,45434994447018386152554990564088674,139867364195,139865791332,145237973862,145238629223,145238760296,145239284585,43893055861109536104855503377111914,43893293574614250444038524352699243,146312960876,44217574414767962831638659397688173,140938353518,142011308911,142012095344,142013209457,142014454642,143087672179,143087147892,143085050741,143084985206,143086820215,143086951288,144158792569,144159579002,144160365435,147384474492,147385391997,147386440574,147386047359,147387489152,147384343427,147386375044,147387095941,148457954182,148461099911,148459789192,44866611522084816285204971438840713,44867086978116139380684467528080266,149531958155,149531696012,149534317453,149533399950,150607010703,150605699984,150606617489,150605437842,150605962131,45515648629401669738771283479993236,45515886342906384077954304455580565,44542112777886345611356556604087190,130279110805469487187167224528493484951,167498630502384936122017563281205631896,43893095480028267547037878207060889,44542132587345121000604190248213402,131607203006126057341880513773078518683,164840336789901392364926563971716291484,167498792781471224110734178093350722461,44461220852975272587126889360792478,146230333572347556178044010528775216031,164842121859836052098172418626199362464,19148456740462739700920832449977249,45435014256477161523720047385779106,37192095212952838642595,50423787154661241454383979504201067197094070259936780049554340,25963197756440607443559670334102437,40242836246231619887554211526122406,4001278525810229389858139904935,4021087984585618641889830476712,26936753373896771997326899487873961,37159692081219635016118158491753386,309729758638744421959111174731772566443,5031294213900534324130001361836,30830976061325863755319075576126381,3644646608061341711345616722862,244591987909753952484379093821029784495,3169281252668872081673844431792,4437086614293784211702045219761,4437010451524426632295009491890,4437086614293820249297304689587,30830500683885788332523516058835892,3486193907448908483642562452405,3723878398533908730527935634358,3723878398533872701730916670391,3723878398533908756916214700984,5070913132336810622118589897657,5070913132336882679712627825594,5070913132336882697304813870011,5070913132336882697309108837308,3723869935610413541557664488381,3763492480381300689683561192382,3723878398533908756920510716863,3486156430305742534773857852352,3486193907448908483642564025281,3486193907448908474844321946562,3644650234838872628229737814979,3486193907448908483640414968772,2674044787859293618926168251333,3327698894432680633322242055110,216680227991626147812073671582868937671,4753961791930654664802058640328,4753999269073784576075503770569,3327718239459457803828834081738,4516285764802221305012859182027,4516285765982939033117443496908,4516285765982939033116906625997,4912455596463784758257938602958,3941850147122770305940413684687,3307889435804919377075756276688,4991683760158784831759117458385,3723878398533908756920509668306,3248480404358026903089242708947,3248480404358026903088705838036,216680227991626146631373964474400742357,5031297842006212819711761980374,3882421773157893877671758273495,4991675297235325671585865276376,4991683760158820886948710456281,4991683760158820886944415488986,4991683760158820886948711504859,4516285765982812925730270485468,4516285765982939033117445463005,4575694797429831507103957064670,4575714142308998702820923481055,4516266421989107470946063883232,3565412400770423373424914340833,3288099321908733349558586055650,3288099321908679299764377230307,4555885338949590164649665764324,4555904681762703998716461063141,4555904683533645479585176230886,215350837716757361802056450171237145575,4753999269073820613670764813288,4753999269073820613670763240425,4575714142308998702820921646058,4575714142308998702819847904235,4575714142308980677426222144492,4753999269073820613668615756781,4912455596463820795851050589166,4912437462133768681051288771567,4952064843050818288247933377520,4120135278462438794664872516593,4971874301383395579727426821106,4714346501600092891192249687027,4734189810298395324043813133300,4833217762395335503453114080245,4833217761362263787724288039926,4437086614293820240499064183799,4437086614293820249297305213944,4437086614293820249295157206009,3169281252668908119269104425978,4555904683533591429792578018299,4555904683533645479586786843644,4555904683533645479586788678653,3248480404358026903089244675070,3248461060364195340917863095295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20767757518659027936927839099986231559310492411175607774597189319773494678374664209246960087188554731128484031387905177771889892741148311872701444456800714392428225612065984004687153623870161808608737294639134211888322068287365164171011942605421207235457946265561075802513331934246364785583446754959517295669385849648049333020830566292176983577098793432956299830364039240386170549088392408571518027498639408027367697189239086372421405780967759418650401405116859342526447108106319425435514917471622111936167062781954713212611165840412808076562321557264766911578101129931952892738517563001928263315324823095223248993244793595120882925039937164401411658268570644525373802657831227202754864093312441206229876925106465531738041892420026397261406113857823509409457258567144613169674994806127911804405974977152840017083243869399470263358732586232554729072751599664318721694995092485072239489919634673509817130440342528510257997184485719805944475825861886516412720954426719520561883077794955817565487829371304216755715647065199242878251846839640332760003213694968602171913776676806187802329195038813238392214275085537685912078925049037837835167082595635100630410269683470622017781260102616714554953858543874002819358306958063790007111986444952918259321364378043645021592958395189154738129645813606014551414123430858253778522417416286621697869670485430776845993843125276828522528416732872548553178970731159981454614205666557143527716989208175907136949916269795789346092514245652407002059670485652997608775202819026455814641384939504064369593135933509856730945164185365002863605292127821491679883480083763867094680045661791274832044299389843390719616673992721280060882613158175059180665081275002529363751301674413037903856784002389433545130172821127718018400794514505603586729692790269390540241423127099832634200425406774670881296602465748164792329651238030069727540747962714964263351225381926152989166080968196776480778279913072343214091749807111982826220381349692360104749315667295239061026279294243506340372416186788989549361687767506987859605714499515686819078815422310041465996338494524085658878833845681321315233495250004939546619520517340230180606542424181965504867495132822083728034533797640191519279437614276340518012902362608979336655615688419917819411085008378909488483974091274406301368562335130949335724822630974628529663494449211020020088537991996558484657743484811907955491676281646805429925321300023011291769672570948195988744156783764406442323647414193069151530032752397772600776966943046719793616505832032941426881055959981024824995840224486659436903055247660968498753507027872521451896240682080065761986759534041365754065826900891327929836722037214365979909304594954122422502515725230806070100798236731031473111332665857259481766980223756376364654828359390870262143851718363565682161730832537919409678837212587278746589637367481234974903241571502834344980231915287958666130504292990178016837939875341170554586599425420073807276523332712029875674411125141969520139671109919484112175763298625785329006719574821752995601689987978937027031295265987790716389447499268665687940102350116231780381883813794355918667916962908528612040902876334321665735852792542938853066050717985840872316028452936020597432657629119138907185983412191927371046120399645464451086976563305021038785133326719460408374542072954063088201079086379196470015769941782627164266207699317666610100041625336518556105973032125445254895523442118128881837215371612982121249158342230751449790852249046615209666174369536207242687587467737463372962105774069452280060451854088229927262409306716273321610340413939180769744784763736550015189219520304290265264591850425967263767012347534873241087253361)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3248480403177309174984658394112,4476666848432160529054062222339,3486192702064917763363886341124,3486193907448908468247252179974,29856964820280173081383961145908231,196739374353883778023104979797872483336,29856974723799454148540266781776906,305742966938750860027394045238614334475,4555904684271605314527447882765,40242836246231324739633639013784590,41216391921713714539212265485671439,4753981135186490356633856154640,30506011848043778176238358955203601,40891843652658051479112226904382482,40891873368057206489992163032308755,28558900523671823896985485186178069,30506001937269170889557269914819606,25962752096817538851015082238057496,28558890615315806443588754417818649,10170375857001016433112958637201111468789570586,175400714450346771851381695739424308123924785667100,30506011848043777960030395153751072,26611551472501989533895802172480547,35374939035030261663501614721932326,244588255807735177291915140219210865704,38944454997077481061004461380475945,38944771949623418457329287430151211,73926408452672358371224151559780156646409344070522357139676206,265862394982955378107340423002442964016,3486306342124979222029353884722,353584789282056866021444330250694630452,37484250253796350409202527268969528,886073374391403111043590286459438851384822646024969279,36347989610424589072672802137447488,26936753373896771997313699174063170,30830976061325863755319075576912964,364226159017851684748678645383053286470,91714892801540740355956259979051239932860737854538,265862395022569459364706811967606889549,1481023850745307100354381416260042961984590,30506011840787713996911619969031247,37321812696675042520708286523022419,6155202574516585540812355049533258839207030161288077089878,36997244631460116396829827500612695,37321812696675042628810070742703193,11770942771933746296432997688884831961569813430539111537758,3288214172222996153545508920417,38944762046103104066194100110498916,212690516020836410021178806148493483109,212690516020761455292052988652118088806,26611719851690145441419647567273063,30506011840787713996916018015607912,1341079759840499971006083916684386130050996685400185961,30506011848043777960030392469331051,2983763960869636727382828469297625650797676,25962752094399687247816819124771950,28558900526089675608276736693771376,3961659608259324773984574413937,364889393821759551409513062005471812722,364228999129663235844817212244012670068,372864761796469046646935904367153880182,28558900526093217473239471461768312,38944762046103104012139907586727033,25962752094399687139712835882327163,26773880095735248403402004212554876,10170294183915800006116259172785885638703029375,28558900489820129916229604101594244,28558900489821163060016115469491334,25962752096817538851017283140590727,26936109651121710621469840138181769,26611383109028836191610010159291532,37970849813664483122722174388542605,3644650234838314113696827481231,265862475865002155865607695309296114832,4516285765982921018718397144211,3288099320875715681430851165332,24989711445502495691966087917870229,41216391921715633288841700593540247,37322139533397595678552304642301082,37159860451945310204367207345003676,10259508055075054223774977960131115539600350366,28558900526089675518206942095875231,38944732330706457938591391767600288,36997581374121130480728698708565153,212690516010896621932289288684243524770,372204042546194121397460360335843204260,32453905642403350847595833979313317,265862476172013705378482625205320031401,37322139518890485843187749662104747,5031294214637899650934769097902,4575714142308980684023291911344,41216391921715633288755936536468657,37321971167507623768772758745554098,24016036887872780005138174390312116,285803329839493228493781202322612231350,5934523216631897545211412101720762143260371225060806597816,36348613616830967308897256181636282,36348613616830967416983647238528188,30506011845625926573037906215738558,2989177901871841599895087603149581851401407,36348613544294680244259755021212864,37484250253796350409202527539338434,28558900489820572764194761377586372,4555925234239507208155616025798,4516285765835455165716335205576,41216391921713714629284258033081545,41216391921714895220887385137388747,212690516020836418285482280756957945036,36348613544294532688325962169228494,886073374391403111043590286479992213703827217709571282,337644682622688423272516633379289799892,4912455596463820727671933410520,24016036887874255834744861137050841,3248480404210543035688134417626,180786690857339584945564070951157767387,36348613611995263976402144514284765,3248480403915305045320213470431,40891873363216485354801648857947360,40242836246230734317731287641005282,38944762012251852897356984680979684,116932263533857540553692416912386727294233739730153,40891873363220765053538114991791339,1611692281590058821290277942656384956112108,40242836246231324307301269463538925,25962742118343085792008941171907824,40891804034950016725963358953184497,40242836260739172444787531461336306,40242806545342526317202417183530227,3723877189607836898926196956404,3248480404358008888690196356342,88431287059663199562113333663126607758584455470327,4437086614293658086717048528124,19148842992262549350840910433328382,29858202820766044518222501761293567,271182714529760371142857923549102611713,271182714529760371142984030935738752259,13630809339457348391521168549584134,9991920881458518703523406581736140438629883143,244591987919657471765212080543328804106,138253991962742876746046859520825105676,364888825597367118773307309445687647502,85507971509219776392542182685097958881253405596943,2337505251030925999026462629140,28558593474646053191757860645674262,5345925186646383832476210606973275168523862885652562025751,265862476172049973448723401007897779480,40891873363221060147329729265704218,271182714559505990934475874395163991324,41297402677987046171928926058323230,40891873363220765035455546491968799,26449272401930184010181749831212320,3486192698523052831418128276770,28558890586300848794961913619979555,28558890586300848794961922478349604,289791500574969112473386983034631888166,289791500535351403996074101564446776616,364226158998034972713555643951269649706,180791640716103037802978328794078911788,26611551483382321910427464744836397,4922284150389104346364528663856,615378959296248039395663155,337644682622696886934710375181049503028,36997502145959058812132676432305461,40242836260739172444772137492323638,372864761796469047827527525084565183800,18174465227865396650437285044559164,36348613544293647100473241506716989,36997502145959059028320866741263678,40242687689799242252957645939318080,30506011845625926573000522282573122,3169205089899388377286107471172,3723877189608053087101741964616,372203474579310141894088338353777876298,9456572320287570972196649049058566634117635404,271180037271499730046202059479529037135,3723869935610413561348873788753,1287202962679106736687261877917840783126101621098421586,25962752021862366931282223063637334,212690516020836410021160769758677704023,26936109645077081469344695127154008,168093117060717443690197038956795666505882535042393,265862475865004573717246933364547755354,366884615009415469799334831305714670940,3723878398533908730527935536478,29856974723800487364426160070466911,244588336937373592489379103296399383904,5345925185550525305981207515778695256649520970978713771361,289791500624483086086589599843102629219,353584951580955029456525739244800515429,22068856289649154070303106226593129,196739373878445893723133114597585919339,30505942512518736502702754286443886,32372647206235387304053464646655344,40242836260739172552926703639764337,291120891117240200523801915211908849011,3169280052597579692217973644662,196739374185455022285189681470086094200,41216391921714895004714603023605113,372202663164052316589805480618274987389,35537247862103076625400500556864896,25962752079892577412450068075027841,25962752096817538760938691644267907,36348583891762914624417102766185863,4555904683533627465186666749321,36997412994933269685059215350308234,4437082995780556760633517317516,3723877190198438993646545804685,364226159017851685929270266100464590223,1377018815095212671564847581162046186099149934054972816,212690516010925636152086164764332400017,244588337016604173298076585511359913362,37322020685109933053746711951351190,32941079624586255494952665792224665,25962742176372263003291684005387674,6204293319849893417429793817512894948761965077322581777819,50423787271391377138772982226333828528676724305345821810990492,36997502145959058920225662143012254,4912455596463262281318677257631,2693930422095688636439908982178,528324492566132183431486885,63606787785857039965609,162184233775764140360870569237741706667,312388539099347892855931011531362999725,24016036887872484803189796556545454,180789044280474099126541025832138448303,28558900526089675482178146687524272,271180037271499730046202059476307811761,271180037271510610378578591138880167346,28558900526089675608296528709918132,22068687851210498055109441380162998,3723877190198438969444136558007,28558890620151509686007478711492024,40891804034951787901631408023182777,30506001937269170889537466087022010,38944762012252443193167342312889787,31885869375747747213878730615791036,30506011848043777960050183677713853,26449272401929003310474641363017150,37971087498152026168042080826957247,36348465030176330186136438178618816,3723877189607710771739761483201,24016036908427175359814274518654402,196739374185475575499934724654927224260,4912455596463820795849171541446,233954513109758058639134019448673934792,137396854330707343444075411873551787808179012771274,364228999129653564438260295210615021004,271179956122054274515806374113321950670,9545775302410921480357166275258280797157301711,36348613544294975410161736666750417,4437086614293820249295156977107,26286993318060046896767398479764948,289788985605692233279457030375621664214,3724005335744968292979558850007,28558890615315806281448172446293464,36348613616830967290882855793106393,3724019843740301400874963181018,13732644744760477662857886165045544297675492750495447064028,40242836246230734389795478748700125,3486192702655213573723934170590,38944762031595994230822947792100831,249905249059174631115108806890540539362,40891873368057206489992154441358819,29856974723800044570442618959863268,3169277634155644630609611988453,289792230989302851790598324310127549926,40242687687381390667784777257950695,271179956122054274515680266722927713768,1101598097845098906585030403009964025950794105280798187,271180036964461581656105927390750481901,40891873368057206489959169092525550,1125538956478426860066823263979586331579035883639283184,196739374185475576975818374537202408945,30506011848043777960023795668065778,38944762012252443103079945596607987,25962722379007763540757770020625909,829421885018197189747188922314487992687526069657001245247674260986,2983740693862845586947964260013600383016443,14274088616014873644859870485899556370529164798,40242836246231324739649032714362367]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 64752769515508883939589132607190784745114027365446558845759416302080340358626677358375974921621799054318268584513773724782402029555835878296910740120264252725982487526755758956552856283366388313306570452852321272175821058197701920288627836637549064967601183392215868012229863552710470274227362741331854042513579680995119618037136755744138449107232024060644793103797758377291155170386837361709364635335948330875957384787077321381061630815152992915095303672746981243701328471831483184097773466436401109926124891122244070287191704297117066261465346677831722904545103954922514086582415783001049357520863395535932014514089263649898887660545072421341598201345362131817485575444528241928992542193325009229938276793135845074942322810866757364733695797520350446211564006678579357457876939384867980764761249223990000849108255256622062015688108751747864458627999041037316105786357899221166362414289804838700400260002648503509295527548022636742231818090505994682748382966876985790716652378745801335299994046254280020379347594147848591282459162285214844784315014205813171831764492737606601660808170141071404161342380840173442633433796268052663028602133217462065506572126012875509800376517589755288752508746971759581803458531965086942431471062729927969476455928011297703431691737449596079239721345072748803209945073726557308100362948459524671865388581717502281673934794324362291037462323049178757355019650045031137723301887751389973656100039532819844294876291156611676305273161238411106904714367882974749677630291270016140619493684475394150136474775531618624016317971527100323643690393203246874215441014784492251279413249705451521130012491905973984703428303228285342760001810924524803325988082270813554805288791155177277608474338213565061434183253762393107430482596593610459033709377145936072601353982842198070109201039343368098787383751922489709574497394844061189451303367921574728111138163884960110152023597853983816308478031325360378140623513066763778520651504441948579530699899097768574643710780789769126027333936690798209435127949278053247486065183337908577095984532023260566809759247949967897820607146790447661991088158666664698345682541044632018212699175622476034580930961737409412386287345165504916025638170153124890100365870967941032739563295520857690885180258296690290628228148040752155629957005966658184867214574626776663841417754838179661540773007701253469200315025405653733422235357560753577653418581917886096786259960688691495458774626199594043254669037001220931649553893339953211069073483653712799288488325306783143125712875965068068121474967552669085238871445121174389484647517804575107533044613497150023807186865226482488720674006172334144391198201320780409867164222723646839704763777512709573551331472160137030530301468098526830619301118837232023369518548862678583973532432244230842527666215679662240080335848938559245502557341584303548652526307085630465283654553225456983169550613200022565533320148423248850489097255678585832537227532113732566340696907019001487412022842893729452019667169676428716362301989049303464755596406192709634698214377876747273206487981082952925303194123375823600634328580426876042299555531494018248450368929573841718264467965438336119852845160154287705325006540524871057234281881943682791920384497525716011287475581461625246628880573821508238632694193527913035080939407691363730443501877580306755157145921919620757977579944545562392196226990945562438288386406065606183524455050635203770289460395749577431172791326495830160079215012247788827979767351269114623552396255944296052569688668048404216798748396240979953397248548417970041657561262285495482334615827501556108913519960110373008388554450514405720326952263436061300235953539287032283868073444812988155351281940792750799074271168144934406223895820894624211448524743691177161056501667406082407147026767032676015812675828377835023374130467675531231765434845079781841284949507072658815588089025949403453342768988308797040393467913887962017675263849455635210620409301189451700148953550906585788312443540299152656947294482671771984499830653165632091044789376827996988107014002518577207487430940977443733758786890172242044966881221867115827062259444178618082)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [40242806535669791468595893700566530,30506011848043777960028201499237891,40891873368057206652088755677863428,265862394982954168886372903193915432455,4912451970867007538901256019466,265865153450081387399248813215248293389,4912447133983083493446827646479,271182714549567412066698020513477565969,22124517209599111930889837118966118070140542486,34888101777375073651259213396516375,6794577987854740831413374264273098843541893816443281488652557768990234,265862475835275876673440246468148993564,271180036974392908297564157524103142941,271180036954558061341822885191557488160,33103021987555305858152680596971042,271179956003212031039557772898600754723,3486156430010504537808870350373,3486193907448872446047034547756,30506011848043777960030401059364397,29856964820279139865498066783346225,30506001937267399876005604162313778,180786691055414826935007816193742741043,30506011848043777960023795399171639,36348465030176330186129841108852284,136649416253,5397724465529006885500142132799,36348613616830967290882857672154689,271180037271470711399096540311254212164,366884615009421516494486259503613976134,122688151111,271182714648602611815201425556213866056,37971087498152025915734948577943117,4536115777825355249546074103379,37159692092101738334143883918810709,37808808427581106196180563319692886,21905774902143333542426947486850647,32291636405231357677767748917239384,23853123972658047252902510973787737,29856964820280173009266984083824220,4437086614293694133112160034397,25963197755239945819331059543711326,3169281252668745956693143199327,4912451969686361943163406818912,3169280050826692261144004304481,4437082994599965161911707770466,3723877189608053087104158899812,25962752096817538851015081432751718,3723877189607836879129082044007,5437272044353652465894066200168,5427395123654208079483262869098,5358043881839388128300522249835,3486193907448746321066601750126,3248480405686318590380841639535,10437984803371554735417746909729934941390216816,2693952182761000181303219723890,3723877189607836898917606006388,244587769029904690242607232778732215926,28558900526089675536219141582102135,20446629978206936536954855724293752,20446610168748161147707222080233081,20122329328593268078390187820588666,20122111424548509810171699703586427,16065332398208747234116273653948028,17850382516155707541265138004008573,15903211768245787010152249087958654,265862475855098635551324661907005349504,163706025371154781616953599482190788302644208737928,9024219781820356246487323188449726153126086581614916705929,13756302622016330773350780332153775620204559397657137127051,1676260544721728074391595157167801099542558120644517519,64492231501395098443409,26773830569670458164952863059582610,3723877189608053071708310249109,91714892801540740355956259979051239862490114399894,16415090826825213277978609480798027707323522711,751366040181198361233567988748171905341772066311478936,2047372673828326108799360798565742073093786,28558890586300848794970709713002139,4753999269073820613670762749597,37484250253795317373506799905513119,38944762041267400859782167568883361,43893095500583696027472894103887524,3169280043742926342063968493226,135573315246,26773880087272767395863820668870322,3486192700884326138248160091829,29856905399157844589200000361733820,37340191655671083146944,101209906883,297767842154864438412470994213272985284,24130462662916104515560362516477443636002922181,43893184654028370315877685861260998,25962752021863399894898354881601223,196739374353835422318485967937972248264,122778269925268863730902738883275895556554373734091,4753995644657599039016400854732,35569376273392911097549,13266646359506584293234476151115174969155659321626912726734,271180036964461581656322210144965107408,2221506864029813853147691788967612498321105,101210693330,30506011848043777960028198278012627,337644682622694464507413823329137172183,36997412993723163165631924591140568,30846685390612606852825,31436873228929464901339,25532906195880575082205,40891873368057206489985558176898782,40242806545342526425350395924061919,30846685513757909163744,35569088038618712874721,33208120996354283118306,32617789144004418969315,33208120860014841274084,37340263730857307119333,33208120983160143584998,33207904660844448423655,35569592367010187681512,37340479798086304636649,35569087902279271030506,35569088025424573341419,33207904783989750734572,30846577304221549960941,32322425044052719804144,34683608285487542410994,4714346501600092891179362197235,25532834120694351109876,25533122368662688866037,29665913599521821662968,33798056470364287508217,2177940749988112413645503076523699211869948,2177940749988112413646683830274003208511229,265865153113343558693827989165887201022,319035490681676628510045789747369582336,329668097554835392830926574128340770562,265862394725460220944642957305797254915,38944732330706457668276424519819016,337644682622688421649203181259380596490,303084186616800300898057299273850658571,41216362206313673724240839773363980,36997412993724048717539388296896269,265862394725460220944642825349101002510,40242836246231618824566134962495247,329669314529122175530332284175172345616,329668097554835391945482858590282293009,265862394725460219911625157221366112018,19148843016443869053687161038675731,303083537579696611559932339797715689236,1481023850501630978185743650274614725320469,10170375857000772697545489007246954660583022359,45434895405768104620070319380078360,2548202530643225197354451471632005702721306,37484250253795169637294854692773659,40242836246227044068126224663813916,319035490681676628509307166423131987743,303084186616814806974820963500683796257,36673023200336669751432079271698210,2706085567765806937787731991388655788236579,766335836433808616186208505792775893294391925796249380,233954513109760473243821999560589942565,2177967334548028111962961260883252571905830,41216362200270815513598770016788263,319034273459790959834652666715211145000,36997412994931203487450418257698602,319035490681695972651595413098894827307,303083537579692983010721373705619480364,303082807254490927555939795673675308845,324351753429644611130101180045454384942,337644682622688423272246417401647570735,908408510449643334136139104302980209035766980789348142884040843056,61388778417533842626835261334284945207377304756018,36348613616830967416990247798218547,4437010450491282843585693622068,30506011848043778176238358954811190,30506011848043778176238361639624503,329668097495384043224927410525336870712,30830500683885788332490530710003513,3724019843740301385481531465530,26936278024267008336379222115622715,30830500683885788332508126117273406,3169272794910591327533938548544,1643315738047225945515640153126960071086684966662807361,957917871879315626062822910633974637382914666137919298,194387434737612861030036070161658319362414793203524,271179956122074826550266030353585807173,271179956122054274811332581657615802182,20874875131029300816727671326792837280591093575,40242687687381390649757184340434761,329669314529122168299154502512848510795,4516285765835365080527230213965,28558900526089675536219130575757136,29856974723800044570458016686972753,38944762046103104012139896580644690,303082807244580152652856706443244052308,40242806535669791468611287131791189,25962742186043669650285107191521110,3724019843887875384255261187927,26611551483382469574447648922148696,25962722369331634455210688206872409,13462805794583781433795650441534215368645070671339993014106,303084186616800299864030824829584777051,2177940749988112413645503184742046965014366,303082807254483672966833501668752596833,40242766921583958967374465425055588,303082807254483672966833497270706085733,12359349148265372008060918864127908967869342491816001707881,33103358707245695955364507380621162,40242766921588976751985115715247980,4991683760158784831759117426542,41216362206315444395499133776535408,138253991913213185178547718289151762291,11062487347334487942603347811156493484757688180,28558870808275177769400370908372853,757360023860510168089579859809052980194415648904421238,2373964665282911193225364101751031268515708,17850580627670784019371763130015613,2337482280554747354984036802430,2337496788550026446072191754111,2337496787664582730534133276544,2337496788550134532463248646017,168164624139949414139414454985749536642,2337502833917084354158994759555,175400535984487510605502791084166538251583221243780,17850580620416196084015860346888069,2505848170378668872755913006982,20528027062451702244878707438755719,20527908220208668718135265504894856,167352464700290156594965065758757436942865790508937,2337496788402452493482515341194,167352598515650383520173945803895060270851409158027,19554421889920217617165332783931276,19148773691802555110586853605613453,21410000446362891865177235560117581748768448398,4922359109693563200872616730511,766335835630845661470992131706669635581174260016193428,19148773691795766096273781121720214,20122537347257945199905438701461400,13658306728175888440451684103284810846951407529731690176409,40891873363220765215667701577129882,1520660311892185421788682554043998296819376446612545436,44218158821611262736342963207118749,36429624379151879446610879682551711,18256278336133659118347871094153121,1676351158447707021379429871965142916111817388424503202,136924114771264948431251200371893477284,200237143482908529048974384255157272050238021541798,146231956214627402597357637595424202664,337644682622659405658518898293504319401,1393942807270115928941530403698914733170603,2373971310124390039708249346681830655827885,30506011848044368562120718799249326,15220692190342092753846846732249496399730863330719078021509252984241772194964248441437327138070454,923175466405729156327020319475632611499548041243290040655885737916,2373971310124390039708249346692825772105661,30506001937269170889530869017255870,87990549363443588043315068865755395761305804791446375331438531,2221506862812799948659614123184756757929926,10004945107957903437590184418337143303844050243884033646537,138853182630759479176638239588758405814068258971594,688508681012107687256783789454078533125814532312768459,30506011848043777960028201499140045,24978152348558735113423779307128925251919519695,1383004394292594372637494593432637696275082399397289937,30506011848044368562083334865592276,37484250236870208234870812166037461,11419359170177009375143014542651196351712763863,37808838138142049045307160898674648,150885228102207156482906656400770441178,1393964076459769102956566077935074203508700,329668097495376789669973557613827825629,170160007765086287672575442036093198303,2297891170954439507351533887458,18256278336133068678422324312645605,2337496788401443546426616946664,30506011848043778176170189234282474,1393961418003945913521901943429441855791084,337644682622694466278175153615687753709,1487686276389514534842249716874403010519696007903158266,30506011848044368562052540487344123,364889393821759552590104682722883117053,60630440094797774496504486105956893621676127682721915520504826919167565823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 288176421281658922762742481527435716379241223220543475950494430390542100348362295656616278200217056954443313098080945095396676444275358600594976111926407037843117725545703180076428320708779953465359498134419153252862746452320230305538278195508903914110775580459111455489933962262521696403717828430700604548260130089354218851701296616360880515172134580555289624060830511191254450746456491150617292323917778336026246512691383218346684318414175635215887414980547276246308332194875721327356067235584398905990234895758854437260787638147667422952723769266699157438262472544089544730587625752598680627714853375433382130929953133878227657828029630403547028839368975502251710384402125496433941603754055688203407271163849349375478336257391321127096642345902408054698051172750703904535816718645955176205271289703455371205825500052228553678610401760293935234583184976287110289649749810407775783937774133461624639180706602806241574617901185681970666395869246926075485639430380272859344678032077315582810485845164644056316308826055819028987137483104912239293703358126226570022640569868540789088667489935467704133341090540925280143685652937142246591535338899073467477679679907404996813822764150811072727598453132812298769171571430468198010909427006707160656906128698311131013165523057779525644725279867338156367968574795515216339793141577819286795757437093279040513607701618367148218218562184012355367787889449469427760594110625184222458162400109091409098178320774718112283828571200912876924978687527533944207132352627017291443593863117702510602564326705009434514100281821771878891839438399880576456377965875517905429897846856993833342006438243576981462511771763792792334747330522314625824790539731314128482380527678515005669573588793361938346502818743916382802668444023139355117705983125978709383492905430216358409905544000036721059457261061802998275929751914067810261038447142496987538116300804455948857088474645783594359539501688874088415523437490299020390365287888015215537262323826965617887650634116181920398489797193310115952834129294211695445666213386383554289305481340210792931321476998607147251027601833583114395259735305586909474896376451833212989484381052490486093419402836384069482412929907552865083706382284400039642243266614162714662263194452896990275070423588189652848279410320815050581729034970434544206470031263304375042590961176697228863066585035150907536768492863816372273590506045808900570572119098573613427044037657224638441180197496866009906660538867627353650500316528599657019952580312958627121958752391879184145841063868629671956083059726271717557979551572124246598174647831787636539704947180907618169339803231664079600920763081551667548145751931053631436528732622324761959588632641170816068551138232979026831604850875801706797413385629230152806840939412753135982681166536887407496285242128445823223515711582799838435956968493847617090249302385358569142423754915212455194176702339087048057869896923011981194297777685261604999621045110885680468710581446419000204021784108634728709248397513039438252798350334861088980802873531013031517199000595633506992403429262736819760271679050389195428004465449990131580453357647559994403191631390243615424074049766070635131803490604762077979998353172133720481193260119532695573012321919717868967565023680380825580463151480397640323900688827774780169089927077226251586366700889147359544586278663205530134758561795787069287128671921814612641672257779059185342635737931217490237125403446486062651151615662040385010187288953615053983008440275036453113971617989742065863606304098793487799666679442769140154355241315498038098741899414863115665565407987786102964199333838448650372324446036030295761258730009818919273082496417499619902342811833671655832403944812071946810212245084449108699475841634819846609449192382603528144324807938564428316639978799688027728792453749173561829612908440087950894759269800825156243957618321854920226734462113791696761562637029581970758536902337350643874350571563121531450234080695182251721006914999104872918589687767617849799011027406509638480655210462529366508133091455701433601794287156329763650431047862523919954335649023983613080387406024569354876126151088903230823704735802563586761691304570701435263049700393334350952486739173383920429467166568987179714106690252571476)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [167499928754838755050949580065713987587,38944762012251409959220845788897292,3723877190198438932068793884685,17363525407934428845555467163049999,28272802091830200608572237516802210341353831429301123251953264295882104879,3723877190198438969452727541808,36601366909707159380020,38944762031595994212790944479879233,304684727318199735325859921,38944454997077333360948881503821906,299849024616298727953702998,319032975355870599116692944390156034135,271179956003212031039557772901821980760,319700104471595153943091194796018606176,6277823170604035631597923543973270124524035808443786436707,18256278336133068786508715369537637,170157979098273340065056150185992364137,170160737486172396063055233063922016365,149555026204089692279617155246125064303,30506001937267399659799836700090581,652581316120282043378655858684080940340876841853755607,1393946130583682472150159805107421611401433,1267787224785706407658229702874,18256278311954552340278507449098560,37970849813664483375029323817427315,4753999269073784573876480516485,2983742023496489556683610820526993813643655,170155788528709076630406241710032658824,15239491554430098944180446413486180313027307456869478364498941105582854611248603046281,164064755065878159770423506893786774291160005976459,2515525451206911432860521474698212775928204,364228999129560476854984011798878462349,15239491525480088904935345073961979397242846888336827884688268222730576492052449698190,75275987893795446816528424480656991790483620077969,303082807254483672967139746443413791122,2693930422687587763454357315987,134470283181828375572295121454336536024563126411671,337644439114893452634860950338421760411,40242806535670381890522439967318428,6039735675043121258177237581257567863383022990802980810218112026943904,319700104679563041374173174479945572771,200600065679593010927202167129755832017164993929636,1305108184033664815802946467946587360902774420002152869,412537259561005863383595705728237746128033894265334723566076855390532293730730,11476631718187809452544635845182790779393286405716752048561,2559086912301857938277115336363394575573427,11062367537364868563430708878168213190034956724,36749247195018736312758,1679326774710697276508292871095224298177278176800645559,25962742176372263093368073793872312,1377628529330326676726787055228661432885691,903463961106505609996639076165794573021610428796602204403614196156,227086119490811309704682218508204446491259965808893484591197317512014709498303,197232257127472558817775539484910042702319708601061980294543709194877990969795,20874826114417728252169942126003682382604509636,167499523265169505050166712571772412358,167499036318967079562135446008051114443,886037202002653917893194990393564453698422566352888271,1267729188228734577747379724752,175755206905436572208720718373902919430874407215572,168813832484144556087265447561451930452480947233241,319032975336047842452453855413989384667,227088549606487285342821715344412841241804209752337457775320997102028870230492,10036538689453750329834217943390246419464561117,27941653055395039465050156294148589786856654994610017193963106449628963303,243164247967748168580164100025422956858206176702723132361747095097951093221815999110018997788592989423861617787871685754212448433001586615750711908620551217842842953323378807251455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1527748902914477693289771192187839154091646175024511345860616099450326172480261852644835645249659518846735765206156444160794486330052512447643443649314014760193584885713685132055707371778206992578232491122823620388509718255114441214289335920312702527505778768284247993648422183790574675303765535308703192047858407278397371870190102941663144981651113372736162790319868512931367416395713337780589028386803976300969837785583936464102136929500836697683124861984572273932312152387374078280041385637335065592768964966985855441945578621027905834830640420089056207588453156524501189027358907216617086128859759310788734453230316817389457387900267199353139578943348747378385939248151800518982228966168502463725406683979141119896248182040237044301010811285478556990867686003365678743274467282081236490453988672663454138764858769103734809383936070419144668129973845922361570182009582406888158073777798812557959425947354702580132562468350061982386669634483404324949146811964599892680698914760713648439678377120523364537299109451914168897753078196825082385367803351550603922560261361621691418583619986448848087353311605847351702691745972135265143881547422596575668497884881302431333252308305273343103725968714568344601480871840598152927257422169618403318532243877094978729531019092427226809372567293971086963961196344546589476535113426062757823401036796434183898186193460610106768539437172210674007797136167115437096268505399104935580690606433859999880019827286357453578388957992110101977708758884371733969321806454587493002235391575872383198289191638442320364816592161140636587121793317233800645097035027997205045979325219861095797499333748906457040520823464224405608691031770739894751833671455860559454320089349001026707722092394494085613491823563254377734949774676971305636699216773646379001617780355376078884257376415102143401970305866103501232447125556467459608274676224384517589796651173538087259007151883519872616364865625786468557242087481558574194647464093857498095407035544365197461777559492487071650197909562770620209460577326444763888345758692226603998080004949202254433182462845620785085098168811845911709977032050603337821324367103373086382183952917752877670150607570299058343576389487885300182234257167661719130227395771348819249746454056639743526420788959611960188738168421091290243159697208834487845961558487967748269563104482750776805409331212574044316808282631822608324151372375008704723086945552189507209373924530318370411654931541437509238059281698701364768072993819720336426586101027716692906380600350709845623312287189221688587787590362194991951815693000355371588277931918082407737313962900167301005093652963971948991902405078819151793477722766454287559703229359445177513648515069674977442847921977435813174370127726566580756779995818546831086127512904945627500071023483425569526558332120211838130495902550271465897538165638509014469118554919267159045910793453532706867881044094120120940463285140418596805566536872788703390046906814346658487378597227214778318252320551996202401001655122353407869929308412416095185557394539043867568047247850082993184776302770410003538699316082868310132373972787374135671559204539049374454270935921518357245999185674395475897504014070713943385869618754884964797708063080250638324)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [175755206905435242331559071911362527409238939640432,29938936276057447385418354583806579,370207522650437814187655836135850779335,10005052861550576072360632763586792032583479489544934531795,754364310433310894367804280153960951422227940547076833,1022704966155457393101238675713988708850751452618149831876549424820588127005011146593024451305,29856945022911246148011396324303594,39025822326019093788656047695176439,1022704966155264713254944072281048934736304705925783279678458236344286969820927934541653451584,766335836255375443310293401360292633074156694531580742,61330135123175799267846982338581412664465660723703935004989792309300755729780080042719210351934029461912044315515,202922755629625703625850382918335125163549027298371825240152051292452740199426810733765502,38782482925964454350436335895683969,1034939119228332536938425711436618194319513188588674238287535878880737191134387980952800437155,1532670932392519310909258068213739769268692940090876836,12555640278159518194968642094876280832049114029958831383463,285800165773683075890510620397005120425,8037395747769602229137157010837046667755080071324679479261046971299384871948531486483564991983892815021712306,1034939117892732830431926713261245598576456826727976579928599023850107146786309750094716576701,26472050623984938860354209437647040511694798543642675286460504971228558433733738865609,1305097952986920271863353293975010547155828300413772746,1236055111683270488197654453512067244205004,156867159731382988894083399462509192142,9411632335020900025727687879402449,28272802091830200608584210138215225098059755985713574927015951535937528789,1393956765137964052431169055688251681645544,303082807254493344373390418702150247401,526612886564465603262761655483900257826063390524244210145156506607,315254232085235109618858530923593533401284966954641596602687122969054850272860954414139572260583052082879513835447295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 231271839112145371257006286309767700140418092237881522896526191395888634003113993815959531230684161249569006474673773469823331790445498274954784281322674512772667550341691105408498436478118446176878187338397169307534495139256767187639522257120207368091173142931985589095901503551788393825737182811898397408253043557894124409468756643225154741185915766907152713133668331308768050683122641510449745192340734031353808812467728352876650424717393396877279140090561709605553709958734327342949920099758651988579975928868008303506518906857557023526187869890885895895549104293303959473511380995192396679167559284347238626274730264388156568052090663586344028279495630568283787616583791234538631915981933978070321431877491834053418461801993473316920080303724534454364182370192047803479882472501833771584518602594003082325500027353854800737555094456348150863054290412313374474661023976899446249275763335257586352980040011031941880137338030506003112935648395861117138225827669300532681297444387562928339761737046581627944668984602873890327300472037960558092948431284870833403986749831084084071337661289786170557693375709140469553902323180994431334169001170621154267471255020930492413605744870356199516804221240359199972680951142582231964462653266711501856003997663953397975529033211871527010080116935178896471911056923806162650964854904877600024073778459175623101215927008341976671834708346272047472310508476554984684362821193937504499507075431734964728543480672713581566851002317792654029268926346776112618175073771029851562907625209467026103238387839265995041750492309139469821767841861386222113875614708189170266289396824242710177797512140024546081794546457616189185357353527497427716576954440227201202544538690426989841286416839420059698664535718728143220076801138160644142505254556118122570415990675934843010741793296346184515647805105208425054902630166157056840077331765428728426964793545546750130324125641606576049474044261310712888530076613616004293352936260485667506878830894239915435096022265011780644520581011841756975175359648235840424890407181774644319512091052228292095100188846826852420010534307470138288720646736920601901481946903136614069891181911878126163849349984210232204416550957297867603805792280324087060274938993824166800300550270963897463712465519373100670983280512228894553605550379450252508730282331311763563001214798162218072772136992729238556798774457225391741465491638716616097297385040344639109507380197005582304494882764937555249016142765005973034708358680431034792376809036450712025159320342551118217005222485261088263320900056711967409757778579541313195649573865129155373185304573837860647843760755249592749150898385516672699918561314316469761320147335583585643360676124979333052016886237300386899040169090846453905650359849461695165071986712533707788161738773948745748028858781543023047846059974898986651975472182854410679863563194267663124351747563098217601682405211923870698214720859122810725691925121952350137995528093)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [330333928368538962083078478170904175624,303082807254493344373696663476811441175,329669314529122175530314269776662865004,5796781854628800291057055425270658161319552609605446967527858810496122,4050774360518389174611678438730,47487223466561369478390227343802564073237520184009989521755579102368736646,13462805794584272093750813947016186719743396006410446284216,1034939117892732830431926713261245598576495739209248937513938054148956749809870432915595306425,1034939117892732830431926713261245598576456826728021197752549697301436464464836203542602687948,1487674217618180654248442535348423026981105773314680276,1312243798051051477638320682212213301814743,70000501414310158847266969611398919815244960122907353549410617112650281281514761438306014366162593250,696982703249530632379302564494452538516965,774433390889127047800865883656513346677346567499956755989594709639015729424991648235006353895311005481449692434963867223817817864475644681889279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 734791835367249474167982901665241596647063265388545031067501053108999754880351122116937304907590123610348839830768694772626501880051168107895646253044781907334248939019972144287101666219825569726446075347118548905416706353205054359003968451751478531901906008378908222490861406093711091515826627660808644943609886737762268740060546349933018335286478718623181251555004500011668613170490144041128233132802773607473983760932482388596056462500145693190905883938383802904773266502292219607011766376972029266295417741659719502047782683054674537399974129093994856374510404066242475971882268529568596362193198937909212549899193669295917189938891173688423035940365422701999531057909956079763663048585845028851717513328191335607725014717437154834170790669293160825759717289931295078557658139333377642525356723222440053209504539741677145925838307151405646988124788766981251478583050846941228584732887013900435907164606105922606651098867844113640608545581267016200190564543748157260677616390914660123590919106172532018805318761897727554944184385193583978362243144333710649094014465492208605363476353103551856618459029855618442657302387918074456142993563533425731746979230055597362004402882432004096822217004642033633368133291651949509097874489562741104485825619939743960679393944271844581629973478337542896276988896521436180672267871553902648850324865107068304305904790807341310182004729220392193739056488095619058763901991059025863575844391781817769614539952900246837703239792882635645023612581062667505746854137559989381510738264924575308785743361954694242648852646444880526350396569535518680623512791884707938916205083824997643296771547914527774135970957595012705904315052426521176756768600832935402371471909806577502052814333791716881740823396225396052795989201602277269518955214949128197884081904320634017936751427850874015982136602389969055634473215245876385663329232691600268926884652328096850120120899239463997404309375993180300695510015340351600377575956808347167228011137947663407290126889283379199681066659445524128388541183962311886928441029853061273538360983222207997197159834149128136688378116715441387761885349224148380371205778614766757929168823885745979980873092740102696132409918393679090791039145638360853033186937076605388714436662620491117141935923222318680941827311523229852949018591525006734370390554080380083098337541073928945735665890889842184716315754766548730684957180018085890016069536155198048603501655246066125005247301629467997079334524192139887561862805791766513690260398080667164718255303108800781105443126654354008435336030674661672563784876782340974414616337454570890429375419723148907640367304751467323436287926222638899759847073054252355911585928032617727784256390496336961391025110344270256382325230592884829423792730787112231646466731624942559858617267677161839802085855493415565176830535730061181469177316993093645650920016318171912)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33103031854804450847416890883319327,126335341539640238089834803864898144357477639981442448287572078880445941785489637086701210,2248360270018290800717692249757,82219324944005122702001919436882086824392788649631,319035247015451933343945585107155920544,111665537438054549007984188400857622215,591068275478398213195758433226533858979550047747010069398639997989947077047376097773436978522466092380291188450764492,126335341539640238089834803864898144357477639981442447621984297509777574156597826634753742,1225160093847763387821367844063146607748817,4842031312869344840761991579264793867598758480709849514230486477503233921884640818582733543974742931441835647056878872284,33103031852386599208192030580418312,25962682755250377268998695906453329,11240670043142655615148938080450976320584165283,8965841583069081484818366458791246500974831578,16020937708524718350797620722624183210678389862415888477598729429599850873360493345449805934077927,126335341539640238089834803864898144357482390040191520692538142867136972832304875622737896,1436796788663778166490567436397948508809922472686757867,16815458853089688723569809985718076696085145584,96421800286083731710794471881475869360426525412955563957430260,96421800298059641770238278448102266884725896661524234554058747,12993132388686382321796384035467195151313648074104861496367805935539109847283777677310,39593719909542588408256914449999871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3537131329118456476911007473342762346702677098602187713109527272823986550801886930569396099856424164654226480385052314804171281912987096398159553810348584039388409099334127425227849771376875513519202862677435574188858912434883969568144470793230535998960727235184607919691136693317135912772020937164274883695231467817055281129274298512165053170621790838921908211445812653639910314989426511693957243793195168573790262092008471059665552528838079569514968282953657046912280949233061701941877551574619278461183789464682312943906603642895358021139241870813746686771634637536441216618041166370339174841526051568690623790385132044746903455598661208227654581761861058632433093298242573906081807352979306817403211039389047503977625479992911342559583581451087826776239527610411342219665881058860786808642341937320909148323305812272333204555935578848352051941923401289454001635994823335109123892685428031952251269204003075752438136049844793882886102245152287453892800796831260508069047574486564127039851654314811949373089107468796863247841454371919200856908405256594313424565268378194991515870639778023785124504180841466959468009070139265933140726988427360217995584735881265025814361455914913089399541970497682497023649454409898021505767329277991017660395509972537136568992802495602206075441469520460156904384714323072068054570472818770784455393524004288459114967377122590332966187090524650390962309143463850176444665418442656880306886382971248164737085786763427931648078238913416593205762916631838334604249829114909861531827694247793438557886767410595914200425020052984266498238441218452672529525507995637325726167681804134168791695689290824006551192891608010836065712669656159304018664640091950245879572392785573028573030198206051168226808702784678071538003520630802124442824254306456389987018994536927489844014768615118045096428859014133038512859331585735650562648846754299840794914625291012300771460654097553827244843249235161770284279773728446359015906115034263055310897226770985266941080957055569607777629975030353198135992862075078012422322891596777856918699487649830393200169989867921034961434916047595404661677114483434301667939582234024274744574843046726348404818860734065969656197326125640172300770633361094967095242302504872790317307715573662967965445181856613035514948334888006851837165664240523143108775329888085096531115115737418447476379651737352169031949260634304482632468689814490550725108402656941518549677393128083353803026158420566192715956718593874052891493015432739108892238082768753582676576801126704778066762218118217856761723805127298780029165201579609263714269332467803335118022761977594313544863946013387822050586592373756116312487592633230905595282449690788931573322452254357245619561613999884780320603924896292819065082521707089262008569585726573574511603369686522012954359546789766234814457879311353345440218315077833191168529560352595207628487975635022010180723368732253528554400)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [957917871879315626064202500735195540386920510324484338,1132574708316795968929658889488231364569464,15421794621538115001200537581164324262387407224297173781980505067111520282787820185979,1377625206584697282745656124770646485477757,310727142806984033635150207,136925088099204199456487437825173629314,18174940631905824673532203854997892,28558900523675365833994817802086789,227086119490811309704682218508204446491259965808834061051459980029561202125207,137396854330707343444075411870747594452198918990293,2337482271403306670638255155686,353584464723875827563219733036420639208,568963797081595160227451683540440499406617511213153729607651523978084654162968337626574718449685304027646,15421794621535464380120771317941946844662615740192320121069841422648646107992678312447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 797743665585251037968637837510270539587268683959053067911884435810345993289231852145408752534000923810974888762498945251964603757315389861295039541579216473275835648497891798260317914238142374677697344847112403888542517628122096441705783492540138209994626584480088373184663684517104226853512469369214480633001880699104260327476128081985456734940411557183637940852163583655491175569455930878460197491786070546309731467079707686106934526792120221971348817808385303194062040585921109389131140089359469971604770729160393762309156078567515569632785604621784953974119803151469666620387688887554224178548771053201101539998822580472731218910540124116669230783792809401021612645673636561048842101941775821552931618919353473430356492804964956091474452954199029777534427299292666951978431557087019246188499523174559296875581359033329495269059856851305397644729407436110196989421383286101685598528829668007794511353486954657146827524714940389299767276217422614581932790561934166155660086726187299898997371841476845826704093897157921938187850712991858254385261302941437621046080353647077047468061948978940818599779084136519466632165685171412831859421552931291922210593235421250961727339601551073179056408988369234338612690007943714848848738121830852265516674086294655947795713190173975187644152221768990206682120801466857651768647798576099151478695105527393636992847045535870240257926827015044363903370387565175435860808649327944595583925611318416022540808084198878771095650157045942783243966435797307828808376512069064783327424801176683789306778412025873139534391129690728541108058076729340060895613803534163506950481743186527247866926338285086743428647710445404560305012261745164834628940304649800191395522051988987547775543168692707415483629359208502348104903321234465564066972834604036806681085802309912916759862454511084302713250554347166066803918643604460070223580551212331742489729716621430095257086488887071754038694168533078426516969044145275270334325661820684852220983014716182514716806708543887857874385960097555480279036114069598912707673068023302060671826016484535021784835589655572326416894287739951377334764296304195026772114211724831799506654303653661256563835946489871825300489601525819719430286681785020106283105593160103204027912891782495046242112297576244696025990094090615829726699969638998503112334543258437508221947032240208317982601477591348903306608870838188868089382378685632646834740328526795762080587728052889001669265425326563061100872426583275328837017705977517465777093035910556315166136535024845382326937225521690343922087263655163401222260240493636191450403203198070829100374093883601431362641029658292132737705329243130305568571116465717623863359052191393173435661309347838572919217323397277489282056626613832767030878528613055352372670851055358228449014412932711114473306452289278604820100512000841404394928557)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [127620492594212726163245535252710435345,30830500683886526202271074499340818,28337225582264580811287,1860289492746028223604591344874918344343563557456825005909387711910359267820022296,30587775367369972208587614129760795,99756051176003617101115190237918798557882102327879,11419293808045283583690019527734396350993377867,19797880099580583540143125543135861,4061485376179576703521058979510705212266738334702699959592199326718628524903213706,187094333300667557924928237494284873444558085040928,8478221253776478137660876932601072785568305158705229005081005737904590475957913748407343175019297,41216391921710319635653171937389346,8478221253775810152549328043710384540152474100216359430873765270843113532942084148953053036391203,136647977764,3486190284213278529707221986085,18418537597247869988723923753773864,10385792183278427856917033696996137,148889113616948763062030858734615407405,20446887501169835158788653668379442,30173936521873600660941497331697652937134224782585998764448120876469267538861214509875,19148773677288656260898231025249076,28640664045419411847888678006303542,3262538640996700573072817827945258346393274619135890658479470667213629,568964344695332603041869476796940532410380216219251092629500440975409998550624679338759920397948700175190,421299992245060051018123843902390928327798136961418860837250640799,4660955911744164704502285042865917722592814479988129496210624561401501323053841249464356648362452736993766318,171370702031571440908024781136967009096705086434228,228898022045508649137038027386437178559736826371272401946755283374706912701435,6147354957672677645397491678672698676462834893660955559556385885957119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 147484133598049433188501860523587894715788405545159581086823276551662414858321166977337693269192508965921909072464879909522955382333926953552231087344756384698469870184206844477348077682289241883698106024947443751093005462998729574792861934727669638036464529638882779304795090756919198292192161923238440622594673200859360380510155986597034622546059022924090141463979832198753732112309772090049234812072063671238123171957059097081405369763300709640813060598808111416057568842499831454116291890522420540304535879902513100148413425096309518088255802565011392968954337702389505619367072899422029844604276790684513274629489326021319745015797497694638264591032206565085418205671182066335885102566098369507771502616897295021248085570577358930018441419061939747912106833626203704307427893213626766678488563081636785745693898585005148140310463955655526557754320096989641875221956907184959614226102014259504022261412547574989342349943843833584066250233692266434593307635006117450689471628264973695099576474159318284866551293258845469230550277589087380822264787400638072137664042851364784961223266455151650748215122677861676110337079600110542577446602312550854497497503829629168855353797297227404898204564045270626126512676844678599654600909449416179722028073072785172055177325191667766963789257145992608831705578722275148658016223656485832624923948198878178320495251333236863243566311258847578155482834190447272781322803000083125418216073283163281601781477612104890092885819957555062281339681922311371178402951575820723678279874001843900623773969038433278240050166621119726265922415840025180821213225153880146289308808559653126538850852278205890511830293825685282713153037835330694500255586040294497057908517130689045538342421881827552470777671030255131294103511336491093753249635402452314133893320409566650338517282536896100623849447248214095321407934110952400711687740220383628283493354514522639725059707322952178582545716015165108805871897784443822451874668004894755323232615156382132524679657079588331973048624758025548610721777235233470932435374318826211546435397697304063822699628184649813078382539897630126197293218651205089445920295459356177315669430673118675163375038734490795632645348148230885927243622554024550310551643236347505250398215904799980355089317952936703721767676693733326149589369323971987138834571497018012335795267820450258821630222837669668441532466833303978544710021501555366088791985351127508427431959602079919693415088178791532174555722636660982949682532634934670592748922428771272783714616101694886343017116436480761317462422007303205863160099219520769585643160269125253703734608081620837068382129697965850317847048804887590794838848342069470489019115853022656656817098349933317398477164063437142450040521498450755690471355605520863224271847848466506994270084321689128630995140771983842276048254800811612175963532112184408185123648218527725200534029553562709996106458169482157097763138937664511305582482470884092963928958493918358900517591189976930)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69453655358316968144759457616814029835251491556472595976358352156356086685396263767459046720941435964,8411471658904678005740770858081426264386924712910586621988071913992284193564751873047969939958845,37970810195953938909756160974924951,69453588510933924964299445112015055965886675253843679855827606978704850928504774384364433405686951205,15578673360394638670127030957255977,1901672973699865201696784264491,19148654835044884864391840709324077,754345308815494158587854797708381748400820957523225904,92807342189007748710077585689725750756316564544994263729483058,1676326311715512355309649873968977877207032602045295925,6309394370839125345018887163113828534194294603188429959954287532027194,88065777753288519842764240022415455139537420397885,1165254440529590815811067881159222723882349,5247803563103999999557884824034729093238472800434162609537,3486192702064917774360881671590,2495977285452462128078141304232,568963797081550330017252108976746251492816317022188688484085428895373395462487299551048097461851534765485,65898505059508038204328399439679444502799407639244432042565948034694531140863873529203236481207119297,34000129600529744146570515530945781514976570629753409894388843668747840810906458566083,4624233050389364907661512254714902963535561532913697145150475933997555501829385031660893680445991687031401955,18691662984522091661440521518952854740842502381953325233358824060673775124159245824936119882067438,4227350263356319904351525436222840453567746048931448561313427720511196539228514340859210472098381071581024254321104209057751507448542047546916192135037243481564589003648511]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 86007082359679378053895224373563247417189049867800746804871920086476866044623404409141362026130691727901023115279544999350024211298167296361535457886667452654088228631300116157585916260302306722491768503007960125042290686312330601964888623395434647625868450809179344995100971790078130357732551839878903627198299785828747614998652173666986257358957565660929445608339334181172769376394713487564633758621826303222882261186519804292664303139317032178470660475490489256862432453539807857718158362610355574888180289957285077692761945585239983655577677359214621651755376301455799838345174553084085126967406142531329224651523744919309290373161951146429544187290539633593067003222063317313680841345609972977257653250303219258587157636309908834224597348645222631661956378286772213999787653776699192237648182847618354043615890911669021080851924302356318313064177950577866556982696958361076837510259515103458064545705696618089600114787099966564666738991540952494903847274543309944577071606693461405106956336106291453346707784217262214651057980740661725314627083367775195550850948960782786277890661322732766074637925987346730114300940858398757522819606230179290903274683664857471483095957274347432734027019522043202001310565287544523472168604785209475778643635940875136818806439980974880007486367519704227928541786358825360505392503424840831486996897073451133377615305419115664506493802883592110886727751101704622291826416532378697953408693865226418263082833657999373971992977276253832668325498167276555315671123306254488859123699740881540500714786453729682219169450383776580215621519421818881646765878418439409836478868970558600828279478874816428275196592732657684554071370211675603081404529313305430446797645467609996972947658103327258534884724908120507552135486767551166289912536930411317452210372814038438943438890852341740094235079203487218177078733345201794684309835905626583636883544594545429242823663369682372626006267638102767550254537499819687096233483022457558603172754194575270096377580779657109884837892238232273438711864714375380396928515260586780493901452499679668344257111993501521240525746782115117215922922277125027643097230491077117351072419493504664415386835389990377019671675551579040006155945742589064267174655833252892682036772588243457879772211184788352976959168055015487574617006146912883385940160889708748604594093191189734740372674594409706506767584729988322295549683105140892555223987428425100744410646189916941894998300624871802591543116095724892602783599041095228804734461238849477481195300365257122785272741768743200512101740760322234519963940490868037104895153491634257379335545555189006846425708841132162431225954910533840334080745106356113860186967355122272141142074692481035346433888849904502225651262368136764610268755820856084853331459951225990487869160193985972712550926573184155400228658738400490028983604210472491181177232)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221253775810152549328043710384540152792871262942539665825365201182999293527621097459242086264,3268295909090913988742438039417,35421351870692626575227,2416733410593332912086616518525,4437068485128946540528741953406,3763488853013203693685460873087,3169277632975053034082530242432,40242836246230733380850596904021890,124841914813875087067253915073370231291052820547580966757624098322071759848206527337967491,40242687682541997445961574196555652,11195665625187754118371030811754408379378937734,28558890620151509451813688401571719,3288099322646693184499247099784,4991683760158262372412042162057,38944732321035051381575368764403594,29856974723800044570442618154561419,3486190284213278512113425330060,168167545084268393155125295984755388302,10794834846150292915297037800674564365531328399,13756302622016330773350780332252819285828127122053290012560,51428221709602057009048320788866080118139421015798198903091089,15239491509196605432633399165085375083777152965793355498827350148346084870796418854804,227086119733454121722807661801010063249511225510147798616063847714740718645142,60360160828884158885783,2060145019191591904061881331608,2060145019929749903983484874649,11196226480323051828628045859867456637720178586,28337225423931683942300,63217439649027957234402058319289606629657084997538,568963797081570700377015453837608935949700409799364833818185183910382785632001932439917954815857403211745,38182514079270998444326476693976922730611545344640511266182374213857002583224628744631297889068116807188450750439,30506001937269170889530877608210408,20991079307323435283616308900774374892009352088965263685201209886708418137335529720050006427657600520058332983497227489095679]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1875742993155979360200945305233376675847892176373321959774835870008320264826086339117798272144329112817975668670130239828130679356574344969867975720371735377916915584214434062969805932317645535033037274532341625007888536018368889203314536289278951561790568899394980518391205233897160586758118428513545332427623753330246526938774726194211880727913322953498239970870764490343278321057573353698086650802786670537275580672814736129551268763633350710192032437929627650861374047254122882651963627606429148564599622895574607397080172765836651630410724910931447297806579805703536693820970889309590671474026927462213620063601580298657887389824373600529583718773008005981962943057171722277434308600478572114830554911606759826102637431051778449377105946894225993028142270246364247798103830878888209181274396526902550734038939542285272781882653411573219955054363442103166587036698938165717838261470524938390267081043189533387315103612947611951955353551556925393051303275785120008851547757824046713552109637148834564284679483331541054846857446087500589891964890294548747338904880782046822458839715731842909639398883635183181068222571899686472308433869826667171604810551763805794829026025342656340263678537366787742589011768522045458867194665253535628998618245221644878977692501065706997334791415594649079682820049445226063929327217896905957663221858033754460842583191253729077538461654373770554880730825354770992446303414205405515091806325810211373195997965284848862867447843573362723190863662479974855445890291413830276122632984905809455946840530478457276016334043156227721167863100583904576507889838688324406563191024260486235261421026240339605698015054648277183950840278581609297609213778478883800225570037460088918426065062693985962485149012247966960058082963515410431050869013466464002632873317618569289061794432876573819830589640843312917663526758240944989207363068412868079456202957281819485450765237506113672588247051158453709625610148030566928789809648515989426942749001797892397816146861695027819145588870277844034377397086416852813803427615556525886642650847056813762699291687885659685741062635162178246330545456764208163776786569490271752192040812559756697012152704872330524536332237013069725403721629370166198010124183277037683244212863288537126778637825321401442117112185726991108699059480659280111678805803332046603200912575733642936680280091204579826365019976955369314935503120328951754582902246455357147594361744735440113429424552391772017020774747697075678259231926148461814416512546702266346286915107462488880231310996369028667254960539405726327350672646489435778850596242509392857399038925373252999478292920152499529248751717769931457684889682400629058138266339811669688888099457472404604792757820126483305285269138669191986158635314490448577667240081792510768876449362419707823089369723403401910226794103601507328514756593575405032914782779586366625163562265812717011961854629810536050657438741502752022831905139832)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [271180036964453118732862843232924774525,3486192702064917745769821253762,11419359161535729140109969975728502133705289861,3496198979155406643385023737993,25962742186043669560208717403041933,19554471407518985271453898510119055,271180767438244252285369801768826581137,13266502688049003564606722262290760831247995960821189030040,4753995642296361760984998621337,36997244631460116396829811392295066,3486192702064917774360883245213,220660610242190475263288186011679862943,36997244631459968714779837960827040,4516285765835347066117178306721,2047372673828326108799360672438552416497828,1263269725669030270859990442574049956180133,991018573960416170035782467046102658560167,2505862676750634485357627420841,3486193907448908474843516645555,3288099321908715335158465966264,1137487099211262991619707323668681674467907830341546176,4991680133381271876496947720387,212690516020836410021160787351937495236,8386803419080318700619971285855252697840704640773022396620,220665883638968400831200044745595859150,28558890615315806281441562759573714,3248459852176353591022632317140,28558890586300258337021977187856597,3169243775968500050368572731608,271179793743935201531046476143653564633,333656836316633305817552518644018426077,2983762630748937618919482424037314317103330,28558900523671824005096066573971687,30506011840787713978870835596472554,3248480404210452950499029430508,40891804034950016725963358684754157,28558890586300110781083786020925678,26936753373896624423361113792884976,41621425985500549017373411233083633,33103358709663842742498945082863858,25963197756447100751516811624722679,4912455596463658589289255055609,25963197755239946611986586878259453,26611719851690145459447255248679166,3486193907448782367457418850562,372864193572076614010730151807369720068,289791906708468739755433353964437287177,4991675297235109457012913385739,37484250245332836636204386822893836,227315350220309965244987583531793985809,30506001937267399659799839384514836,265861908125893097928629742072809140504,112691631100516811390105610326378909613065896205696038297153817,28558900526089675608296528441422108,4575714141275981034693186760993,2177973983284185192088931761632634967273762,2177973983284185192088931905767614252429603,30506001937267399659755852475969828,3723877190198438901274415640869,40242766921589124326005875112587559,168166895938199380744525814365227364651,4068696123096243247032124261232866931395616791329499222751110589355383952761270573,37930847710032398233904,3288098111949878052395382518071,3248480405686282557185776169273,13630809287473538148094316013433146,13630809298354608466457516122059067,13630977667871357835091935800897852,13630809283846317967368470204559679,111663589851351532923123576310046699840,111663589851363623361983411908359270721,111664969055216670494908551014881210690,111663508979205855856342450098263044419,40891804034951788063798386862338372,13630502289224865692149346239885638,28485177951590149632331,11062503686205093290140650945922930095686758734,13631413500143965196026425134133590,364228835949253840413778238286907158871,2373951369351664029293851857590384727798104,35569592367023072588121,329668746621660527871495769567804371293,20528185524822097741389988782256480,3169277632975053031883506987362,40891843652659822492663888360485220,40891883266741374988945834997723495,3486192698522926706437427048809,4991683760158784794366862733674,12359349206360820453414006591137123539552439241546044027250,40242836246231619959596417774170483,18255882127613418893479757279244660,37930559479656246522229,2109692846564936687389403361654,180786690857339584503274569742009250167,1257893372778368798768207868283,38944613459447137696776123197272444,1034939117892362270416074623401059915269878492933429249082882931597131908150058465767660302717,36750328120520745791870,319034273459787332318729569348214174079,33208120787447073845632,30506001937267399876005604162711937,32617680861900292338051,15239491525480088904935345073962018309724119294930803363163987977745696086991319445892,15239491554428111214264393929854764561896096258249629731155285439706025372095522910598,1034939117892554950262369145960740300311620223542839665486550947900535034093448195934747996551,126335341539595003712899734301887196649305108197060602663914531624000610868580651035111816,265862475835275876230610102189967290761,22068687848796335998934887491547530,32454242323406195967356131177148811,32453905606135280750779057419334028,22068687872975442687037827812274574,22068687848796336359231651895161231,32453915510862602157996980765733264,32453915510862602194034573877719441,22068687852419423874728469138387346,32453598578867075655665925619200403,265862394982954168886372883371299189140,265862476172013705378392544385272656277,265865153450081387399248793392632050070,180786691055414826935007816194279616919,265861907957533253618979808002338992536,265863855068855204179034262163801256345,1366734840804053956537292051786639048028570,289791906470745566143690815281185599899,265862394982954168886012595401109549468,32453915510861569176366446142828957,4575714142751846661379519197598,9078979841781760212449258325843997546976764098508707701524009716176001255914929546936758950801823,180786691055414826935007816194279813536,4753995642296253656997729055138,289791419692917496797961727574533386659,3486192702064917774358735532452,1679236159914102877606296427276954150971231876464259493,22124517209599111930889837118965898160835670438,79660492936467883474770346387822556013440562475433,13756302622016330773350780332252828957529831944266040488362,1851304241647729460772657519299194056716715,1287202962679106736687261877914213118602244123659874732,204621648525601571581005268208812286973050129789357,13462638168748944895287801095900937153268763978209421701550,11419359161535729169855591981099876800440971695,101247788698507840752970481913238579829062753855411125547184561,75117556087851800179122,194385115160649109284937266895939258811567102308788,1257898209957657029955302306229,116927847959074342481795875474841435524776618897846,2221528797671473080157210126990177970434487,37930991930773590356408,1053678749320159694678235250339215557217030836318745017,160187633324859440690181538999708529085,20528185500640629870074217584243135,112691631118475743554229235782326936076889099780895284891496896,26936278010966315509361283783242177,16949922198678201822398045373802688217327710662,337644682454299560315707180920108331463,37930847780401142411720,24621389435348732077344247130502953082060124617,40242687682544653741017831586771402,121319355060043456867103959883122723962839407636939,2535534551182082512453469057484,2505882019121224681634197516749,17841990093654778140898217966927771475083014606,2535534550148938741340634198479,2535534549853646672587177701840,20771099032401516624012920167707089,20528185500641072772124357736116691,20771693258128516459573154268426708,2535534551182082512451590009301,20771693258128516459588547431215574,2505882019121206667235688034775,2387020432536660297979678798296,1911600680795654940527782638041,2505882019121332768023375360474,12457177439293018619502659234793907259870142043677623169499,337644114596339792437102513166068855262,329668746621653270774803219640522224095,102052238062825338714268167713283300848436385192031986321371618,6277859094679656634524377340962860769398362075331701649902,184525465712713895385406775583240000645609768464883,337644682583064662491989857758230458868,28558890620151509451813686522524150,2466209906472713450907402613239,4912447133983029388669789581816,40242836255903469112285819234071033,329669314608361219262993334145736159739,28558900526089675482175947128746492,289791906777763158809924283651164090877,101443947585965496236774806129533321845420179609845110604935679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3783559368729299557163539889503118818032574793444519099140708176995967176110339398493397818352894018141705522881278784106390306173938698023742029597027685107141048793076573589416843227095092181884181118792350075093600218241252456509999088921509602652670981154896222260438651104998542297773791911372798617278694208777053372221320931919651333652734256225083441215264397749058117949305112508149770642062471410807535663655121443283141620077968375558448114634246676593961452172653620486372229778802559581700735526320555129805884672988631801276689495177623482436092230437621042849662033718058871288054751405457656132783380414527625138273856679358623892010604061399392711705901697478729198533244229872815802795478367287268146317376481454960094211526892158727755355832331308563406270317071318032072635594991179096330332626886933992123101833781620281809305920827483171891712003280430462277561826414024225978067580264815866821846667206412292595587569517082659339463368516985465832973762570476807022647968448049020163489413228475021041380160121727121410155787872232998363669736673110156712943991485200361562466455888694204287573889402072933464435334797622753968709673877107400350187899053081314942456148146227979610673709235546159528635538037157689632262792804468576258735685424042116543046290596236301395127930570458585597187576156611835875174573636350597420292576877897252594954110245244252418714788839762120042609784496350085010186140753469285056906444097460844728039940364273854539581008946317029593021489017878456843446784909506756616296188290983826789831333526202788782279778614744696626534447704752124476034467897937112791056795211879189829418147932332648474882682366256319767719044058489859770743145319693342857181589635364314817323340050398089329685780816175112308013417316732191519275019942696167970112427975149289478018469533557031805117037276505224890386677217754514902238160086972279212325010688027412462064428798441804238820417094532223748798938361325865434022275872233230543743839030134966405417180380586549564662196651653182636010428409126398689126053986455967834303403812645844676976170925103301555749430380373984589690952019277899993857838089047540104162809223904128238874046932314910286020596663999022264268543274525405745412154073974005090226142023426737168324671028026899450381190431288683980698449106829215860571046725967217485102541705410604038467674489068834721318988480315649114491154465810631987220677191816470228624551572811761708122373044096077803276681189448108158714628748225566711217153456252751141299706207466408123689823000792168794292055458963549962400141012268723488804195590041443729832401212163483974736724022825458386301616832177722009979739372808598953572270111279496316729872577461032557252134303621157312297290804057359854310365618556375558307475358761685816820783793889130606864054704904065977711661536257252940489883056882894534400464488874292968675712558213961983155204676621226137695964521109393503629349218314291738580421956465308348912714729784258491094190467164722407435004066196646296268754261853246710529333322270209500805772505963034538952082363210727440861874906441136083942451342387031398054327673982504863136637710303773824897891459481897667772437769570804458221178917264305248461769939873807406841853698257857889108969661791851940835727329619693697577980244664222740575062923387925268586669616332439867832127249106521397785417099287753031732496907263433959174004596026597480699102365254097487470498947609882745223272078866052848233853735724468291806743463506476563115919147412236004729798950335715239932178556654656476534344450554789653388799046124925127949427685490170086970274293125300008585547728899570548124919987449291863530179840698789523927642407168691546332466435712470096240825476734666658973601997505782516644602143549162129053341284750657694252310857494665528638351721411778)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15239491509196605432633399165085375083777599056929882763651449510487771782061521744393,27894738026043368124938,38944454999495332574027354762490379,36159455849409736716812,40891804032533493234229237238247955,9817805471703015012339220535161365,751366040181198355249445651310438463997031452672373270,24794603920237097759257,14036695174916513031689732054692378,36159744079785888428573,36159996281365021176350,8438354007677253774795458509812255,1030072509964793888285479154208,33208120996367168025121,33208120860027726180898,32617680934480944673315,41216391910833382162625612026065444,2386981745582122912755837678117,37045295756370409796135,1030072509964793888298632852008,41216273064960471637612154258567721,1267729189261932405253372228138,10142165521884763948152958690636331,10385851542738602906417452183826988,41216243335055682440810580035613229,8438354007676810980761347649974830,9817716319468299885399385527562799,364228836791055485127356282627592663601,37045439871558485652018,319035490404363551419693611915342885427,1030071301776952138403402068532,7059120438022925444845341832917557,10304107880019143528116435353711158,337644682533533763769576553964515209783,337644682583064668247518231704147440184,14036685339096487350910137165001273,114988526060193936835862850669652849210,2765985239882804286623818176166197327409724,1030068883187335044397955035710,114988607486937961018789917805312062015,1030072509817219931297756230208,10385851542737865000632304926306882,1267729188228734577747379728963,114988526297878425411871698757716914757,2386981745434548960166161265223,334986226591490000208136304727717163592,37045295756370409796171,334986226591489999765468490154216370764,38944613459446695713587870778896973,2548196546845584564548161780683177544233550,2765985239314817513388170656539887715070543,1238076657496312551606000923216,1355841817540826128760945240623721103340113,1257825667914451535548186735186,114988607486937960871035812434447807059,10304583255039596262130874476769876,41216391873348564340362195088552534,194385115160649109284937266895939258789570963681880,337644682454305604944805254065981862489,2228529045707235120633845756506,40891804028900812204724027772219995,114988607486937960871179936418616685149,10304662483202110526468468020720222,960720059814269966866069434975,14036685339102980784990061744206432,14036695228109691816591184771002977,1030071301038974269258257936995,93546631938848998686961087592148020530620287005284,1312278362279337651528174765217810003636837,1030083391035112247087541269094,2386981746467566612900733366887,334985658634503497718475150456691208808,12457177434907264756882493581137387314425349610856776315497,1851285632130309276821524684123872390918762,19554352550766775135300547095671403,38944454992240596794496287590953580,1238076657496294537207491441261,7716972602109025501088857538793952302015459950,19554154456181973316397352738206319,836011934210659185878593579934414260401534927480193297019931570800,51428123558050982675361160461151084885606560119301927766438513,19554154456181973442515734490624626,9817805442688352403513587660337780,9817805439059803696941851830956661,38782482925964454350436335090381430,319035490562844057473714137451725632121,10304662483201372620676722619691643,1034939117892495664712679640068683431967256862852746439106933866605509854405425376089927168636,10304662530355678051965987264770686,1631363214824352487858413715102197100981522960606671492,93546631900716103347507190240950434397852726309509,19554154458600120463837352816128647,10036277337309508370996634897422416371295466121,2228525420406020251993724531338,26936159154215434277492537510376076,28558890586301144014940089031897742,19554154458599824955626611087618703,289791500505637215537536064767609189011,12359349206360820404413345754521984799793333988055610831508,119635793591897074991226274265495089816,2060145019929479681378708107929,16876678292701649848690133898375834,2060145019929515718971820094107,1426203646406453473859739202204,1743213024402977350323561575069,1426200023318577680278092362398,16795825970994305611471315230274208,1393934830279627669643348809082270298682017,2060145017715870166034166362787,2050240292608072463455361708709,157122042300372572255394467191012295091108507562662,19554293098212818487381336563135143,11683628666268220090055996152754857,114989661706785193137358731559469068970,16308800550079038218395946270077611,1643317930611963155376500246694323557773576076014400174,16795825970994305251183345040634543,138253991814171936815566651898286682800,2060145018896498050844085203633,1034939117892362270416074623401059915269878492933429249082882931567421347207209339170081321650,1426200023318937977042495976115,1366712239546580363955553929606751016563380,11683628666268220090055996152951477,1366712239546580363954373175856447019922102,11683430591025788356809543882388151,138256507130108296112859820171941393080,1990840931387127273585348457145,16876708003261706191251681359344314,303084186616800299864174959808869937851,717515518303448555317310267174328157020163361882324139455368901309,227087666263920308013961232865542129875441101573820960371773555659383023186637,84415795537822322981843018647689802447,8438344104156939491753259316818640,14199400225020072074659448826213073,861709037697021438619011363539,20771574415885778080750279213036247,36997502142332281569483576286917337,10385554437128141217330561565635290,10527149620692413974282139140518070785637888733,19553956258823717182899386040234718,1733325221746545752141097087711,30845568350570460852960,3288119874385482498208415920865,128283564980385018664783566356420506341,19553956331362808765213609090986727,1034939117892495664712679640068683431967256862852746439106933866575799293462576249492348187368,751366040181198355249445651310438463997038049742140137,760289799247599611144354073624083158630596441909703615750389379821,90989227102747979093165479984100282184559783326449,128983095350493317943826121997978807315475684504308,124841914806464393356065678566261688250496794444960790727670268589737401667625222475461365,17201464280091974133500795528688376,17363842320580353201711796018230010,2535592586705838500459817054971,2387036154918914060811007275772,2535592586705838553236375188221,2535592586410618535487403045630,2535592586704703454788411044608,2535592582129947014878112363265,2466267944505857205065466098434,165508439768320238995011160230349779715,2535592586705838485066654266116,19554580369215722666703167251133189,2535592585819259739250352567046,2466267939044846263118873604871,2535592585377042346230762025736,20203666998969998495977972689384201,20771574463039050170118827137413898,20771574470294228869703456376075019,2466267939044485913588917711629,20203667001391391351618618278916878,2387028899739619906485035315983,19554540746671098885137655751357200,20203666994134294659068690996769553,20771653702082487701280215880282898,2466267944062630871569598624531,170161387127462157100508743357990286100,20771574454573913101669821623939861,20771574467872245267848495725392662,20771574467872097117430748182852375,25828054105458511295256,2613538739502035667554072724431374457090842,29856905399157844030683277823619867,418007777706226047664017075651938639579518276237516348544478982942,244588337056227926256967619716410815263,5352799597129981891346124964091477166863790881,2535592586410618467291375448866,3451271433912802474994417948705582982161461642073737668320782744826663,1225154774826340323530076837660871300231977,124842339809796681127162116992076395108249806570814768416493962540876317318228319440220974,364228835949253840413778244883976925999,2373951369270534390879245175894595722654512,733408569652516531889140971059191387795362537435411250,319035490562834384590336725035862569779,835966738881975034780854945757838125728197327197384240863963099965,93546854973506954994915663637617016742925465826117,2749625097653597440090985195940519065793357,1366712241574851034881663821143466886935375,18256159463663199952351171420107602,204632709760559575266820580668938252288659029930836,204985596545651556892991489887617775736952730694489,16877015030530797865328305920029530,134467384095860878167055447415792729166507779142491,1034939117892362270416074623401059915269878492933429249082882931597163340369014456309917004636,2109658992509538397338682897245,18255911872028565255181979997451103,22581427135289880064864,30845568350569387111266,14199400225018742864237818748089188,9817716317050595892299058685162341,20771574467875786430155100827267942,170160738040767111679970377354070045544,3764950870194554634023945706688843793494854329472106568445869563320305372793254771,1771369313819150802861703882825603437837010933975948269981013843070960193363358584,28640555109120595478054205842371451,93912810327460687107211807670735253738770513113983,3231289546075416631187289106709194210405974707252788448172046155491486480762155910,49017005308944788196826928673361862339851476887875238458831757,15603919849183183939721140629062433231878689652705157958722318796918373124514636739473,1393953441662088712373903236465506812277651,1267767879906341064549555876764,421297580415682144470062499409792660499481682378232491159361008609,1897364677729670538810577939868553929700455819768619967313817156229197978058994683,1257893374254108302674739442684,6277679480510658619393349315457989552911017209942095016959]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 84476497625477433217768912020205767922768777798817155518073055343471616707698607737424246991557175445829079854686255899571430561337255967627961301735087321683132150040323787308288343545694002579701248526368732889190670770672726630093838095007096283429601435879702208707363446065831702831396015760806219421273495796830962570663047990902207677226292666771044401840924169712119404154341420076061846382994037800382038730402323493923544854285616653957810404611361131107766848671556294312258171219842325656992547700457115542285879390224146112332603916716913993573512644935500720691907234720550855954038277751028311499840560726001813874363699073890020660643592762363261800060223832140041876022452230190559073493982078279211371776099992845238156608831375109516012624699241292111401671869900142684530829652866531655299729103001060154097370907649479229882025884881441426352831773030869614201781628117449628675675550040390833332307430951811197518256238219870787828557907637624986159791574918085512625778041017312560463444389301323531814761858973900768849826756762999642803982749965897108036443348863353073182838934439529054813448657714322117641876660003125236579215681910679113080009925690255546714214780198749554822148284605168665613244195784613696681447000912962161215034366192851389102973390140862713823586653613237640297514701816889477595818439592670607297627247741019633147110793239361903118720082562617112254197504842444667740888305065179544803058027162590381179838660817968342829969475144176783549298495351021983669789735495793525056347767592869074999649308229272033219258347092505437398897312379595479021430438926333058478086331682008633784796842179438639922691692283548835447162861324752916534280205218936744715111592879475079631560872211953642990430756278639687964548529648604888795571985908386651831514191572958327992900299078139549219219992324745356538562538266431715433845118773097127447213851943688123022687010264038170194822824304504708467932643877020495477782786556630763934614508145192676992690443226013130113065889591374663574306510704138101169462168557956068433909039290116305531670800460219797431230428870696528516421993617034579511482129435399686840000611629287334928920365423229284012572139417100947080209860077800873506057511002653751825184746662489540037808627541032296772793276372931102929387794088065822764069396225931049419033241302231551502126242887701076942829703484096764280796580807691755648683383947968098094578767820861831196313844025570859976541978128782369156733106879435485125204297326313803724018936011787904169488470701514712769702030923054523920053869270767750070612584005570129673432407328325086832396291531641998099023100966619039463799050970275736795288334581552275293428677394577289867161851719869845250318554656042645657038786103840418352406381411438356510928632396564362156432257141623089405728059147827868954092681766719131336726817267549407113327328271338747181894816978480159141408011706471534266961467173564228245895778049279080313894798251363473425849111008621355967869159677651493044780858910047705736984591727630826196167739942148799276724442755999642038353182599329462392555518085682514190437112426178181755677397271373700348195475040948268433724635462618860731704419153668302590840933165080484409116487670509306630130616011260893237781940624613113652045930166661163748463876421995002370694714156911353425945591017366794736789659264561105876003279089737908196707847207234430402604560590669970862358308855960267836505236491909718857468037071303057157560568417101098454838689680394615053022938870224899938896682170280546368530529822634611977716773886162234852753880359316750106253009635726369601191625334635386835107783254403727801248467561338350623278840468227216755362261861920168484895821558754462883625603159403521332195033935031068478656017208354869030229104834214412144588680459287209500245318)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [16956173520323575589329266997627268748053498476839516279995670147435171860584377528823222343578664,3486306341977837621598560236585,26936040320434881524086893888025645,1257893374254108302674739442735,1911588587403604474133458990128,19554233674671162562282486300685378,148889844377954074544778608774235141224,19554293119973778622556841079059726,35569520432560378328335,11419266589442883630173454338232898965065020778,5877939782690777017902419343674005911091881977855983402015152073717105,227087334643063418635953175660714311158674817988511072434835529757978167719304,126335341695279282907729437288838990515248857182568610845531843660929536960903438311470475,126335341695279282907729437288838990515248857182568610845531843660929536960903438311470476,1312282348989610845448694322557170812466578,165508439847594342166538919526330545558,10385851581428361637165231176791453,12359349206360820453414006591057871196306353852875601982884,126335341643391756426710999588295443975590403311468088157934305356686757110624325225002406,12383294383052428739840673927193186532675471420020750923175,3451261555863360179963670379155928603886290822205265459600042591106489,4660951429520616971420672165598008563187801581030097434463574273006332037021062463838885251776403571671676409,231611126073992849652250645040712421365573136992667248602680153443734538270207]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4733766193356035922978182580255733587481718175564336495077192230286412673847983053239182638430302847461707936890053879637053451784088798930303878925749774767366974108468686248391548874311853536572185687420817108760453093035575496749736743906117027006284236229417694888764057790732370965341998997766842103865198175911909642452044168560983942705339842755952211859443826944760949834401046264985958823576399609735786621012716933551799404159327016873827775008073810730876112221582225083034553938627984207011741267782336635283458882924946364670658961228606667804660744355282619091223604778689884226189757253230793072916738235462153173973010114175231852579203929171911967466088162928556443666087483429673675330714404148494629140230703353411632328834105453154427600107525324942432112158794040257769398288820687380024364389253251275378135182701230950108669849082902568929311180150340825472744119242503599624809267884558501767129850156272322175693992247417178597338300848874482936584850633441277203595920912678052198045549473947492126384272749535923000896171512376205166884010041122606240867897780887608736218679043305171773185535828964236352864472400639022470321500493961452229854485945333076454068433954506625726510344587083309740242078287477205499149423488956647524228569723718524513627024246034318347269517167086869011864160889255428601064359083074989920285803242633816943864814843886047543991606581368349106788781079762839312528069825062502018261317389187690528604850497149382731602496813391846266168657035401784596885774348041089553560371201063251921057346394239515282671393344392795765654742203871933058649738753813774600176212072969249682525671701182707363449077324270295508144236470266489989549019822172113002480731352206142003015742406656020818723545574610772357030344551526122449358684222118203931790454392878311728660442129700012935805121025669353330784031993191455645386736575371324969362251148683768913180936298733012349004297407283658381571540744221679032434708323372413216582468898788058641002083525243016864835820323935556258134169324079409236205116387869725864595022537752052912203438787586749928189705770014169168712062994218998526806834712110505414693328331728484538305481495807788664194123385121107505094579421878157443827697002393681506833340952194243821990391909881484459637510824575168341882998015389584079522995934564601387737935414186334705793943595904821679970053960555690484603899832444934235775931073941450043998919600367946124170992431035889759700220561743116950189698479761776293850848403479939882467524053003221226397618091627516996990796086955068465079343334033826867529218363561069776385831894242798296936562599248366992760709184105874584543146324311155918124008508013206400390500464414150133625740908562316764952202993028239289317488386139987865810743505020376418203778045660633183892259433819959301155637667934844378001607066077832793387140675257588178499851855566702614144399330311756017653216444824)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1426200023318577680274602538713,4991675297235271586599498725087,1860308493750646674995618745453109615078579981289191682548561006818111829955426143,15421794634203095266932495066930596188426562904231944355216575501365879260034277423064,5124688992646262684287718343633658661678192849242174401229132226645349523146478562923283710371977120505411153888360806376,126335341695279282907068915303480030155138712831961553980349634237204237628254879414859755,10036277337309508370996634897422451557278529516,19554471370042137145224853465020398,15421794634203095509575307085056039481232179662484534095723444506914998058913846376432,15421794634203095266932495066930596188426562904231944354889759330994538867460908627953,5517651500422405074106080074218185165917417919884441532402,114988526337492505783542137617920931827,1034939119167727885578904842913133871074330126123275461972761751725166819650881086031233398776,15421794634203095927454480425890956298570913511288809537099183056293871516019805239289,218039641757635863015315305231656850306044954329282441109665416207557105825790,625572386797639484546980895140555504198987372397334826582307373088949214167115907496729911203207598285536077233534975]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 39940406298086390857315110215803848549944897742613621984660800044394934678216955181301910538588975777971722236082761194864014940171068089054303131278733809816009864461440497994138825953855708608602902483568614686259942259161599331236838550791322523217967912028299775488312602714171277693176245925204648397115704471872424451731500187972502200649594356900446958944486361425162349489039572500170832352812973608399573405794177901345997603446930789423870118915336649728534425199578660303489788347438073107812015191626966884630100843383995423017105201848908578046525660125326360259830545960534409729467860338064475652522375969557392576018667775305020698737789973660572635072135853701050350929690556287434736010976963023220727369374175329319554831097855033873808828653692070469880227888966192235610356247911401089367877494132288099332291883391201274326191401491623405569311450673926932219691076703097404094508377604469640733910489331699518574015440263155389766229037339001948096282844512739202731115446180265658960632147383920413851268012702369608039017324552348933016113600314231120940923909538100832766981300165245187921339332650473823733643208849227574934066168047331844042193687655867100767208524199010905455597296716541440362492416068861586231588737919461519187474199094846599810985665332342086398636116049616541104188785806336234019385765150358253245453835963803715203554089474068596398460650159584199242174200262661927755541832563536533982132882160946231363688309437129127615552714449672722109952796698888308037207346183838356575341863838987308109631625287642869328751381950593057174772293162644738229428535023519284385139058599429349046729576372166833783088624542848132753478302050513303594485104573427349935903078498709207203161159302512923726057466706437141544033226236745439683901094950560694825480855724615005580810952684059265095925969686443048987308866218636200464692449853440649047018049899613751946304717213755655561157048967171105824524819401586666559880916264651454180155600106871010976860724047476977643860434450987213545974338418750111185794637100927750309659821235108791459430967638791673183977194790016128790004806366899170220726059226224100110243376809538906951878359472435034257382690526018933298018293163164022222278711664709268963214011868089027863244140804076989550739467260994137081519642973904738878320770762516205581343629077402092292357112613026414550443527478976780284634766491949773330432375087335296392406181345367635152932328164910561400025197294552396054383333011114709760096059765204390200118768988271521854561568242719357685902984188137262681922589442825358669945836702360692407852252879014581416953764747779675935227793395875929566064845136404280258555582258647375361458117084088902496167273225546900079876011955164303247737719289276517197265773108814785295481477471868115601027863263582290658939285005779453934926548950925316984584)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [140912934811337505180836250700242761774,1393953442067944868701392162080277924526258,10304662530353907020419723071961306,15543211439967204007937682449528290909264365405365123902082788673434179068455522154731,15421794634203095266932495066930596188426562904231944355018505095080218416050417547716,15421794634203095927454480425890956298570913511288809537099183056293871516019805239751,4660951431434928659831789283409685867867881595279312416779535762127959059865056459043535032085612038379911678,503904233997629399557868667917775196484326004822717212390873768584858124794367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 21901487847502683409658019347329361357320607564992824022777082393829212568718100533925509318926191085896494785305396091413837863185651971447861847479035965271505435090980382295709288743690418621765003278345016460758413709927844877116129845783079939706802598182648824684668684197792203892860029313080020929276533179163487558469028919395308776589822703205624897533792545936495455866036647303363217530148571859012775408790663964165781622397768540178856404912068909757181055977124468525455777545506926219665201997865820254535820284325166199437439740445485784957855439550132524089924604139254571717343837089845009759739028198786278691451103350087319025635288486220357392295389029392513825480251069736735593375593278816172568955983888942056381906328363196618834434233931524953737390968638127375776852718684183394345199162869808354289280829792077536598240422510586907695085647086721098404542468275584803124543685063033793586771904669663906240199937782500560728323561260398538678206628359350847794592033812995703985752924686072890831402120781425233725568095352082957676773373015244857785079149396855503585824879601133645288349338654535432864467715735915855218003997222267271586881727410645983538637481423366312526821431162070914977864719778825789782248592068084748521010822566472166226982743158349008577727036240577039423036034005739830529350019820436125984537980568645287277098735777778818160469502897398521585470064891463073700525909293827993844261053367188725872503379169168243061251379997473859089751856925796151614331234365713470862772975073329975759511231485693301541835893684058917453787285523524081519318000612471563541823533186173969518886807663109590255943272533517307279045200144118860216493940633246319421162776825059939884240195517758302555944669950435552369476740472124275689980722305365222628912202517082544337913069960004128280830053008737134136255177962505617471016914268134211527750606328928440339886250820906247650028618018134611607132311218559442993843226512844682813978863837090980494658364322603580042558547590317553551198141572619997326007257459739641009063477878353906131818952551002256570491504572458539358812879825125911957291228717212309504172034021572649740859267013175705143211462376186825721343739470265268774286251008942224525292507295127379306863059491972097719402421352922667510809711498329058625817888029410375970070955377550741063421803674863473657962766246199303380633879413485506777913610815121155136013549100476390876643108109260368126176526463082241305133897546364875229683674075731393229758985184169125790547955742819067683543473321700118303338596075056742463354403170090056691642265929320553871188039944388080143110097308184348879660041868991588864028158799436363685256587746584081150336517469100635967129232471366165318669757818716625996176977903328372981772)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1882543290307995027701720589224926292532539417020501019869495829287149224113322555,10385237518433750209812224358857276,3288105365504759704776342026815,29856945022911246274109986061990464,4991675296940123685818729282116,2069082299643335165261950204491633072388677,14603978709947192748305826134997577,15421794641440101504786742639864142861613907757565360879102863594484870592972816759402,10750184340468047047859177008174673371253455469,20122051956274826554981376516078191,9545775302410921450646606070350974741998320241,36750256177261958511218,8118413265522240329216083730537981940565916276,1350389320245119387620970065155448862521974,36749823655775870499447,31731984843626957617788,23466870864023688690301,35569520436958424840834,319032975336057515630780924444168272516,37484250253793840462774493585717893,31436800905252539316871,14280529863435858267098835233290888,30845568346171340601993,19554580369210999795603806972656268,2466267937863894141124943133325,1679326774710697267865146436521751110732973415869299343,15421794621538114650717938894436321790913730117966061346717079609096889214794058545808,32027385115312187357842,36997412993715193163220819190069908,6972804756407366298735789646738558900676243578006758954233991184710346788898077588385838544072794788579097237,40891804028897860221205290345413270,1643313179616490225834548598804751378102710446443739800,14199400200840226471945235253967514,37484250257423127759676315104033437,334985658634503497718150761527189813919,303081428020906757262238315369885973153,2466267934911910791726265645730,38944613459446694974918353094294179,20771574467872244691383319874091688,303084186616800292780480968582647888554,134465956837265841913997780406142033701107562822316,2749625096193244116198960733310068602813104,148888221507852150630163824284348824241,3451271433912802474994417368771865634163519201777733129089819209120434,1366712239546451609727806831041043403225779,19553956360385292577325120567655093,19554154448928418254548197777717942,1350352097479781365186255307161308840442569,8478221253774656692894569016993642977027793029810464469658278391280505677932523778382967334878138,8478221253774656692894569016993642977027793029810464469658278389901301824884210189554554247429099,3383869908481731873615407051011429161987179476564692463122300103408628,124842764768616855505261554559143290939969146243674970990376974640423207873881551749626879]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13718247047594315568213583457388062506125464402125153284448667269463414289465985303193920781398597945865202280834218374746339516262493260643999679725434159203856041947878647207729592232531577272898334117028378919008886900913973809342627164286409005056803802085579688373271026310836060425031278166939999763630160208917939097670570788778304177572829440516590657616476659549292851504251573806502850662712411175312413365734027694627224947941317800674959435757665762869819016578266518644627596959771107440994452750238896719439647514984667084839349349167132093220184040000826802918544749401793349182707478139516432025543311019156554726122000741680612049762715651898473853304713387350210208822539847789375893220641909471079004618345692992539321172402672528282254227566500688531304074175476363068379287476985595951525718233247896216858324452011063653555150366988546890366977974935124020123184323694254056468813825959602292598483926621484415867420087791599911963521783343459650996001243630624015185445635432686081407368343726045878922967880788646934579049662901907522799622640089842484176509391434638971106790511803918989305403210555325594817925959975225525131495418391023103378637134863789489927594998781533148197988416043596322396551019107069511520398981217729016589825381365161129353662437787770204590260347399335547116471466358959706564099031279278021541421810572156871304300384045290005396960834290815254644717971053004494960957325587774811746581643954666666436591053279784193673012645139043683642580770676805738686574011661817799025108219646674785943469563821191226749164361665787274237786231056835832522053140006692167921502034674658975935357103127372253086790589084021519244874032392194949887337322982632711738894538546229198603257118446127874024409601405519405960911081915585041641053585687319844014852038065403356395189162940897747933442328540399424107664236731365637691422536881161679859313835963422239775275801743611151756203226192452296560094912876170882521086329732795699858784497336064483528628380658089887967220743530549291021942685078288637716011362032321615867014123445246366682698762767786080004839518245799254216490436464263831107882832593633304322109514676783257508484399521473878823928400072654943661927743923778749893101084707875951661331477132470290333026545995496953322454425862138370989545962699806106621958196492849034946275692335617306993874760560929586878148944216245190635213839505412172548342256773100960236919983018654786976010215106985207395052567502091249590776823829687860310724729643726178117626292931190947381186331269233932628997353692790375415033354010413202993693476021327626787673857323521157788706398421317436593837708764379158729136725909585812350148560692723857689342088332089692992218634402223121461109848234112092911710807831933527966182312364153553675641179283635078406047741819948958970571167785600452309160434298800532728946920592725063993722169365214613139897615418347924543730737660114746977868810332379067883311116068373707690672985264890923318186655142370907466616917057772461749880261629149515573293344652054850442573161784826230986867627616598654818202539929674055183749)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1350361405726922347851711104100805563235400,15421794621533366249231346986550566683995917682860571267140468682802197191860244561275,1034939117892414147081856569457231808719213016334285213581332811435582003058275188384383221214,8478221264222026838634345076532230155761766295270080981797651111309375792245179933138329597492730,126335341702677306116216891645163788341944248758008055952833180720456781423364155293941246,334986226591506925169665014304342654463]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 55107693675730187689052970438886326968457820123239191955034248164003999621200232962275526527728237673360472782378673710567601242493403522308079720628940111841816042684176206820713741637103859420506363885718067936883109095225942951941592989659292974763522533679751765894510424963023323514041030596392392330836522936299094770045219220414372529455527757221677090001960096382523077039338854311255027443626839411307728683623887795663040324060003066119922032712967655218989787649270199028919388035760489348429525975258572900914682728998793787166117927050181205812312523074544135299957983722929675021992878907605890129562225066305387264967548045021772498230329359009455546039128050594366716342702038514110249119102882738544858663599809693882303292235056925103424889923266450722017845312368834875070391784008711639295626193217651306252638367781997302409944879444540727300213172857502556692984914202046689360030655896265656459970825215081773839220140996582149168426827816012044442021493629053628381718286616304981684654399412448155227645516082092060951740546088437287383724831528733264075666858949304176295703855683771884761984904609303307170542753609775306281156824501458146789825712560601884256520354526668898887034735822046923056467885473718061487605851102849491346279581104651757410051840687004580157305013952469044473526258012558837536835533790551222105874414002243042998463575660520351819896115808667634461463711403157645640266697038643900292761310207145789624299345720407845012032266062103301773658355493832740073253831994758155643099257086479505330295955441569422579419132201821795366028272764022107208330059139337497532465734964228030707071133205174855078424220154596385704384207921542447977559574817382265223176394110460073981935995814230809527223848870715474672124429123118353937450988545927186408006476063577561356437805425997166517259527023638847720150020226411345377698068639837022458013550444543398921489427849502663217027443392659788036006392213866760437119202438765597200294644396688379740940780495521733685968703594048766111049604065381578485647846532426863432493952764358459523939242531599148289725038220772233076072266958410152628809983804215792308843887885275906424842623062809499058351208273503979464247473925044414856089157837492694780677980184462172150449414420786254227234909654216803255112118024431993673778764628002783200403705895657809219745885959357787744416255506952333351641863034405504509071594150678935045323437971056852351154643280671571688186105573513139509283712547826114100582934828090626330722243793373686322430132884851577564118313183868869821900660463086893558416869371115485834891217914385165427269106778005298038189641154961769650671730310181742879791297179011212535798027519932100591593678810096417644345813878612511191894133356338127353099170926479985683840466284645773836658778255690404723859027977128567336849383168710060148102479764556032378442830350995655414753836722904)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28052081000228269161511579372282904900748254796270426611470269986000453561]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 442 s23 15872 (Replay.Compact.unpack 442 15872 119804194130948929149545308210238732537291721424495360069826017563861098173532387203717792893309969433848835287866698632486944391244504378831930175262989363603653997624161934997787768285953440210881425353755078931809966789384475432728331486046855144848237439523415768072798472800021109495262812180308188619592447486977274879355666663394040527275324026333368349398640156932128443441471019390941244032004342973294877466868864373112060115271765465481333436453275227742962114447550626677743717159276973656339745600943710785705013619056384646983416500851575842718859558755321603435070895669463703097657743439333851326238202800302305484069903177887018650824140765872968421606138702319552341609319680914736039850201906684283383663630646429136766799810211085752915661543217921179759371252517083535229789838923305788176614044482812671669780840701829320776171035607521051468006190355574999242298576443789512769420432712635275207969280473908068790936655439596245750055893553165149149723891890338435760677766378412220346483963081240941363338912805731304473459534826224330334695253286532265571705553800864995846535674914615784174687133747561306952941579881802585350480039111219529438751697780524428178014000323274170980993726978554642663329040249766996201571144907057083195980158732175112875701091609250501476601834320914445920692542735361742025885030152999384673847544685447686957661481377447820333127825040222527553770732797395920167394619526823482617889086790511103566209037004812275883249699788632870975431589077023164679586384385084797400542706195123068387332637378485171826223838951959850477022547631768626439532431483222834193639767551961177165070952303730655347903025193858365508490330813347257193840805416134065953480655989004395033640179649706536499309881991207967416679049454923380912458349046791625202091467570175038766397045392150293364509945679354346123607795239243945153720556675850421667521382871642803801346069715925803642089999696791079400495613738844280776107288836056932426575912253222515224494675969041510907831097462157708519230834617535307913704369970319082089085213517281665952657780026859789663102823561366077336644934575145167039159128893231465111283841796501652417838610450106868171269065391833702543356042236169957072550027045583062835932985184844353894675931424982359430085315857959994405530214666272999024784080378308551467589476728834983631494080042662342524971187401355333963984209480520172683327705871463749484701968405481262527171079638909823445083661485366046779337283427064693856226503281562680034008)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518128338168920995180194201471523470786986627490643976 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16313
  rw [show get s24 16313 = 32566525313674753300084518128338168920995180194201471523470786986627490643976 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518128338168920995180194201471523470786986627490643976)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b49 : f 49 = true)
    (b55 : f 55 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518128338168920995180194201471523470786986627490643976 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518128338168920995180194201471523470786986627490643976 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=111 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = true := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b87 : total t p u 87 = true := by
    have eq : total t p u 87 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b22 b23 b49 b55 b61 b63 b65 b76 b77 b84 b86 b87 b113 b125 b127

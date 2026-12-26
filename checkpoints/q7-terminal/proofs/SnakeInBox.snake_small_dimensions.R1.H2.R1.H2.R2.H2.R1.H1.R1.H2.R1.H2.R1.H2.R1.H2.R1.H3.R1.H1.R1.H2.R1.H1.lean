import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 653673445696395303623195672580)))) (.fork (.fork (leaf 4227337) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 42334217674757) (leaf 42334217805837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 668530539777937239348428750854) (leaf 4309263))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387633859443150674689409028) (leaf 4276501))) (.fork (leaf 47830433718279) (.fork (leaf 84114854322197) (leaf 84114854322185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84116465000473) (.fork (leaf 53332286906393) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 4325661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 53328528793625) (.fork (leaf 53328528777241) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))) (.fork (leaf 4260135) (.fork (leaf 737863646672391243276268879882) (leaf 4374827)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (leaf 62125695688749) (.fork (leaf 752720740753933180650568089616) (leaf 4260145)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 31339772813363) (leaf 64325524299827))) (.fork (.fork (leaf 64324987412517) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))) (.fork (.fork (leaf 4260151) (.fork (leaf 66524279136309) (leaf 66524279136281))) (.fork (leaf 66524279119897) (.fork (leaf 67623924883483) (leaf 68723570860077))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 44535388905541))) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47834057990151)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 42336231399437) (leaf 59929625469003))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 61028197556295))) (.fork (leaf 61029271330891) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4342095)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 53332555800661) (leaf 65427317907539))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 51133398212635))) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725718491165) (leaf 53332690034767))) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 69825364418639))) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (.fork (leaf 61029808365607) (leaf 66528037642343)) (.fork (leaf 62129454243913) (leaf 66527500755017))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (leaf 66528037642313) (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)))) (.fork (.fork (leaf 4276585) (.fork (leaf 59930565173323) (leaf 67627415068771))) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 59930564993069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438094895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4334095) (.fork (leaf 67627817787491) (leaf 67627952005219))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 66528306159669))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 70926889590901) (leaf 4243829)) (.fork (leaf 69827109511283) (leaf 66528440377399))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66527500640313))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979451))) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 69827243696219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 69827243663455) (leaf 69826975227999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 91818415939715))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 4424081) (.fork (leaf 4538769) (leaf 99516339658901))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 101717107744919) (.fork (leaf 88520954912793) (leaf 1010224360840251973481186525208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522397) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 88521357598865) (.fork (leaf 88521223381137) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 4506027))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 131403384938639) (leaf 131403384741935))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 135801968320663) (leaf 101717107875993))) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262704726078))) (.fork (leaf 4489663) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111747289221))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 132507191877839) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 114912858284177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737994057491022556762914902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (leaf 136905775325399) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 122610245099727) (.fork (leaf 122609976598687) (leaf 4563499))) (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407143526567))) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 130307900154029) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))) (.fork (leaf 4489711) (.fork (leaf 1228113899115946189564484649072) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4530727) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 139104933028053) (leaf 139104933028021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 4497955) (leaf 4522489))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163835) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (leaf 4465183) (.fork (leaf 4432411) (leaf 141304224751857))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1564735))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998977949721))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9664815120) (leaf 12885426187))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886040640) (.fork (leaf 14227767307) (leaf 16107266160))) (.fork (leaf 105562780467216) (.fork (leaf 12886106176) (leaf 12080021539)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 105564793733166))) (.fork (leaf 105565196386356) (.fork (leaf 131953475846196) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 123158187999296) (.fork (leaf 131954281152576) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨(jointC h 31 0 47 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 131955623329876) (leaf 131956428636256))) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) :=
  ⟨⟨⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530891) (.fork (leaf 3743883) (leaf 4137099))) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3743907) (leaf 4137123))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448950830) (.fork (leaf 25569968182) (leaf 28522758198))) (.fork (leaf 30670241846) (.fork (leaf 33891467318) (leaf 17516986432)))) (.fork (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 22080389184))) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 23959437376))) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 25704267840) (.fork (leaf 26106921024) (leaf 26912227392))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 29328146496))))) :=
  ⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 62 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2531395))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3285187))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4137155)))) (.fork (.fork (leaf 28523003988) (.fork (leaf 20738605168) (leaf 25570443376))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30670717040) (leaf 28523298936))))) :=
  ⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 653673445696395303623195672580)))) (.fork (.fork (leaf 4227337) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 668530539777937239348428750854) (leaf 4309263))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 683387633859443150674689409028) (leaf 4276501))) (.fork (leaf 47830433718279) (.fork (leaf 84114854322197) (leaf 84114854322185))))) (.fork (.fork (.fork (leaf 84116465000473) (.fork (leaf 53332286906393) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (leaf 4325661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 53328528793625) (.fork (leaf 53328528777241) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))) (.fork (leaf 4260135) (.fork (leaf 737863646672391243276268879882) (leaf 4374827)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95111849812011) (leaf 95115071037483))) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 747768376060085867642511212558))) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))) (.fork (leaf 62125695688749) (.fork (leaf 752720740753933180650568089616) (leaf 4260145)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 31339772813363) (leaf 64325524299827))) (.fork (.fork (leaf 64324987412517) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))) (.fork (.fork (leaf 4260151) (.fork (leaf 66524279136309) (leaf 66524279136281))) (.fork (leaf 66524279119897) (.fork (leaf 67623924883483) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 44535388905541))) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47834057990151)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 57730333745221) (leaf 812149115899509319876720754696))) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115309177476872504115208))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))) (.fork (leaf 4342089) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 42336231399437) (leaf 59929625469003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 61028197556295))) (.fork (leaf 61029271330891) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (leaf 53332689952847) (.fork (leaf 4211023) (leaf 4342095)))) (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 841863304062557166928214392852))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 53332555800661) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756404478836625522758) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 51133398212635))) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817037))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725718491165) (leaf 53332690034767))) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 69825498701855) (leaf 69825364418639))) (.fork (leaf 70927023611999) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (.fork (leaf 61029808365607) (leaf 66528037642343)) (.fork (leaf 62129454243913) (leaf 66527500755017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (leaf 66528037642313) (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)))) (.fork (.fork (leaf 4276585) (.fork (leaf 59930565173323) (leaf 67627415068771))) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4334095) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 66528306159669))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 70926889590901) (leaf 4243829)) (.fork (leaf 69827109511283) (leaf 66528440377399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66527500640313))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979451))) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 69827243696219)))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (leaf 4268551) (.fork (leaf 69827243663455) (leaf 69826975227999))))) (.fork (.fork (.fork (leaf 69826975096895) (.fork (leaf 945862961526514563876414799934) (leaf 4235779))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 91818415939715))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (leaf 4407695)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 4424081) (.fork (leaf 4538769) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 101717107744919) (.fork (leaf 88520954912793) (leaf 1010224360840251973481186525208)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504))) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 1015176725534081272640691126410) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4522397) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 88521357598865) (.fork (leaf 88521223381137) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 100617059377319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)))) (.fork (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 95119232573485) (leaf 97318390243373))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 131403384938639) (leaf 131403384741935))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 135801968320663) (leaf 101717107875993))) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262704726078))) (.fork (leaf 4489663) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 4489675)) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 132507191877839) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163737994057491022557568614486) (leaf 1163737994057491022557568614550))) (.fork (leaf 136905775325399) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 122610245099727) (.fork (leaf 122609976598687) (leaf 4563499))) (.fork (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4473315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407143526567))) (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 130307900154029) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 132507192090831))) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))) (.fork (leaf 4489711) (.fork (leaf 1228113899115946189564484649072) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4530727) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 4497955) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163835) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (leaf 4465183) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1974385))) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998977949721))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9664815120) (leaf 12885426187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (.fork (leaf 14227767307) (leaf 16107266160))) (.fork (leaf 105562780467216) (.fork (leaf 12886106176) (leaf 12080021539)))) (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 105564793733166))) (.fork (leaf 105565196386356) (.fork (leaf 131953475846196) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 131953610063926) (leaf 12885450816))) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 123158187999296) (.fork (leaf 131954281152576) (leaf 136352327729216)))))) (.fork (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 131955623329876) (leaf 131956428636256))) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3530891) (.fork (leaf 3743883) (leaf 4137099))) (.fork (leaf 2531363) (.fork (leaf 2727971) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3743907) (leaf 4137123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27448950830) (.fork (leaf 25569968182) (leaf 28522758198))) (.fork (leaf 30670241846) (.fork (leaf 33891467318) (leaf 17516986432)))) (.fork (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 22080389184))) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23019913280) (.fork (leaf 23691001920) (leaf 23959437376))) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 25704267840) (.fork (leaf 26106921024) (leaf 26912227392))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 29328146496)))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2531395))) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 4137155)))) (.fork (.fork (leaf 28523003988) (.fork (leaf 20738605168) (leaf 25570443376))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30670717040) (leaf 28523298936)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,1644360053834124907879560590187592116539405,26611551472501694385986224773140495,3644649027684030516660369002512,42512821916204311943080085215842326,3763488851832612090560235606047,32886730854116157514563312765433374896712696565797,29856974738307891843248747082846249,43567269502090665129625028923592752,233962301555033768375663631139632320566,140940972087,299849024472097771527082044,281815159004971260743622292214492958782,3644650234838908665822849798207,24989711405599679413259709092335683,42269670743487100654289191162679367,3347527697054309484932488564814,3644632100508856551023087980626,142011240531,1287211731688800043706501192404475069912759643485245525,3288099321908733349556975439959,30506011848043778176203174583111774,3268289863133344097525284802655,34388352219162156208226,233962301564951795799709967101868380261,233962301564954213651349200758264303718,265862476112590165051119559366939250795,34401264525765547754731697400451183,43162096766047774152942870219264113,24990355211791360284353322327609459,2308641084901010426155525582032168899842164,751328401830199965595201289394025873053751355124289653,43242750948432238402841872903016568,271179793743935201531046476141237637249,30830530399284353119650688324735106,252567355894381476621443718037472710788,29856945013239396743135804331036808,265862475835286759219624245176182509713,32454242362093741088905258800255124,289791500535351403257753963260164870300,724429103592760930810885179347523987185035580486455454,271179956122054274810828167504234025120,4912455596463784758257670164642,2911758289621937579575088451747,29856945013238511299404873109770406,652578758403213733504426509669478600073641563648954536,289791500822561956476607493682885169321,32453915510860388548481635418869937,42594189297145527381072347183255731,4912455596463820795857493037242,44542568424457712653901311507501250,41945152189828673927506035142103235,3410846323653959661689171095856848811134996300903062259024968233783500,4555904682500627811459051950285,3268289863133308068728265838798,40242687689799242288995239051301073,30506011848044368562085525836173522,364888825894483607501085370367162192085,233962301564954213651421278145123487961,233962302485982816232872466982086414555,1916619174420104918231852760711298420084956,4476666848432088471460024291550,29856974723799453788243500499112159,253903155380969617994779963607809233120,24502874146735860711267074377715939,26936099741556029352577140663914730,265862475865002157194043504385235357932,30506011848043778158188776342065397,206045106109543777467506061348937240823,42837340469862738669863241236418813,42189155130579925709848240271659264,43486615319706200879726026239840513,364226159007942117296540336013489213701,366884614999511949042347950134049902854,44461359499843887198057040104984839,45434994447018386152554990564086025,138792112394,41944676733798531495709248820711691,41944914447302065171209562179834124,139867361549,139865788686,139867099407,145236660496,359571913911343944009470142126040813841,140937695506,140939727123,140940448020,42593713841115384949275560861864213,42918232394773811676058716882440470,143087669527,143086883096,143085572377,143086948634,143087079707,43242988661935772078342186262139164,5318318563466990818758951768349,147384996126,147386044703,148458737952,367547281886053439246892984487722881314,44867007691916920606535985130705187,149531955492,149531693349,150606221606,372864193869193102738508212728844259623,127616597381139409817474135336864092456,42837994143311386508185462827782441,42270086674409139736314939791773994,41863963074673623860926996015354155,43163225779453746131677400647471404,43487744333112172858460556668047661,151547569558994949788781544544769544494,130279922101853633253984182421229277487,44461220852975272587126889360789808,44785739406633699313910045381366065,43812342201985809133755960339599666,44867027501375695995801217406472499,36672854840490146402280107889758517,26936753373896771997313700248064310,4555910727129671834804542804279,32291636424574613711617968346075448,2733434475017242671953838477625,4417277155666058993050818908474,30830500683885788332523516058833211,3723878398533908730527935631676,3723878398533872701730916667709,3723878398533908756916214698302,3723869935610413541557664485695,3763492480381300689683561189696,3723878398533908756920510714177,2614577723545570838075144278338,4516285764802221305012859179331,4516285765982939033117443494212,4516285765982939033116906623301,4912455596463784758257938600262,29856974740725743914825768683082055,3307908780684068547398021353800,3307908780684086572792720855370,2852291226636452418628463628619,4991683760158784831759117455692,3723878398533908756920509665614,3248480404358026903089242706255,3248480404358026903088705835344,3347527697054273456135469601105,3684254645279851767947855532370,4991683760158820886948710453589,3565412400770423373424913289558,4516285765982812925730270482775,4516266421989107470946063880536,3288099321908733349558586052953,4555904681762703998716461060443,4555904683533645479585176228188,4575714142308998702819847901533,4912437462133768681051288768862,4892646137836059539611008307552,3644650234838908665829293298017,3644650234838908665829292249442,3307908780684086572791647113571,3307908780684086572792722690404,4555904683533645479586786840933,3248480404358026903089244672359,3248461060364195340917863092584,3248480404357900795702069694825,28559851264043388645279596993843563,28559851265248772635984480359682412,3644649025913053013600563106157,220665883688486002845391156710414389614,40242687689799242252902669551702383,29856974723800339592255804840251760,29856974740725743464459209144701298,265862394982951749853871815225852301683,40242836246231324739633639013781876,220668399459958907385740074008964403573,220665883688486002845391156707193164150,30506011848043778176238358955200887,29858083935000943687647064321692024,40891873368057206489992163032306041,28559851261624356414445016544874874,244588337076039802588127547318951383419,29856964829951874786206165306413436,233962301555043439782256570371100021117,28559851265248772581947881634042238,616660894164104129172203921117630246207691343952023935,181245115454917082018488752111769658049384592707968,1287202962678927056298359362745851655836206944544625025,700478013689610189378700419287856688624043645751792003,999812544253998590460794385441513639343217746919920010,36997412994932974555177245632369038,12163153856342387330883731875086823016473211476660699271567,2896563935180329289225474785376220488995216,181245115373247317113187939999496747845973966066068,281815158995077412869040008558193938839,220660853759855111717377115745044271512,2945617771222271256450609009104409631658396,27098557114181036642074973939634589,7293363314002512980241931748546218321608577305529551392033683117707681,29856974740725743986936152702030243,7602057936872654852432700430013319804888357645171176870311,265862395022569459364706811967606886826,36997244631460116396829827500609963,29856974740725743986936147869995437,2814898823222011153470953464510555282018734,37321812696675042628810070742700464,244591987919657472651178308204752179633,29856974733472188510733840984478130,353584951541336113086410922290035364276,30506011848043777960030392469328310,24442994367444551125851605260020965278664888759,233962301564954213651421258353375973817,32453915510860388548481635418673594,2983763960870201269144515635557336877109692,233962301564954217193286221088143970750,265862394982955378107502585576793051583,26773880095735248403402004212552128,82949094671481843373575393894257782575507810816453,84044997881132352725441348744195382028918178451910,83315049954638233650401529767700469010715954385353,10544838505996790878585371873455051089480949450164382470602,281815159004980933183323050757386932683,26936109651121710621469840138179021,27098230258113899537011192430301646,3054503476176499251291902352299276307010000,265862475865002155865607695309296112082,32453885830526723783090145503744468,41216391921715633288841700593537494,281816538684205374434173162794622652889,233962301564951795799709984695933473242,233962301564951795799655930503409701339,281815159004974888111430989679873495516,40891804032533788688449568587387357,233962301564954213651331188558778077662,36997581374121130480728698708562399,32453905642403350847595833979310560,253903155390880391863926667978708062689,372203474559489802933572223882201469411,4991680133381362016668612301285,265862476172013705378482625205320028646,281815159173344405303593612030386639337,6228801275881620815423597829110066634963583132510355198444,253903155390880392306648525745857991152,36997412994933269703086823031706097,353595011675925481313622101479824364018,285803329839493228493781202322612228595,496689868601691145850439628450846791006972599656709120162655733665247645667830,30506011845625926320820933382345208,29856905399157254167244872430817785,30506011848043777833923005833187834,233962301564946960096377471987784618491,233962301564917944548577176378059788796,4555925234239507208155616023038,18912295184120147033204779246008433098511094271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 589196593626797351000457427970633474188345524989858271738628233663615739666173671259532103030237953788410281373947483549512644203422529961626367154824954162281472432173627316454792668444206064398265797568113878207961770176302239815996262583720101900407975776465452311860754642232404551359358890695589142981002358041002932268756138507413288268944725633032719093274287659363354307610491159344302702446164151893708080392248506446821284590546617280603064899547025588121704078109107530804405223488285988232868864738616182424277745709354306880423018785474655799663494879975062421486290074633217235146017331140860494686496298038988211671789084859553898985039392508467894951851827975189846753213666305480417999022800912740436488470544395326233226028138108696755995907326799903358266984666745463889084458315468683915429952195469295788033158142660734335844475217147082494765701677314838267342094329046453089810750032443269380960172016925843614280252411560496028989510574632890346580051912575567711808491809278262237258619029794173160184374906221413871191252109229142875024289707529802865611688162250419189016118730527265545175497338484506434751988038190006424116139425909214550295595414557040585310667970528409645572907533151732558632465426456111761978188463275903047538058079045888857469334916171467945151809765480450758341993952737107419959839203694666298524282743154569382044495077686746152702670517719456589382259232792352269385693401354244336314193917744526664298058222083716760795318345928605865510891069601721226910788180878334130559597229418195970867543434112355395072615260018179976447463182390977434082880081319397313883933838840792098867526761963420626017957773581694978252669360108338422573245995953264412568785276220339976994199853648028027178975548571107477482361366185290690880540982695343974663307585269983523332272983555878674056382907564090698156909870449054244128212594086958727227468665622697336976868332660047450884948964376793459120564139356362929937519336422265693425175350517130197160565450327495274189416233961650283369232070205849036204825525056053016841179883991239391381828139117575375938270489975477133226994843803462698807875249101913556686150232967331736529274815983420375622975018571429092820970641733765587812765517885729726915152766955521044751368723778043824247589738181005791360008313450656923447503022633543117358632985662909304556675794644999549865345956471917117630577305597220168144436393407831687182284015506681304693194028739760070296910994762422719509166862687088635549884703966509455248601007687250065497867880150610231599841065369249387800610040653925702955430693597669243322506258603225387501370359192694046308426410324696452838314578429955976698854413502314119551486121409802393600064276105382099504991365838083441356946610793512911256517483377257409123352853349070250262920617997562173962651669121263951321669094730108727103357231257000427481418535466651815788741880600347502781563804385529159385420638139305064356529013510784402525496825737527820345573399261519240647743930984851055022760775494891397728464694908320064993612621369412526116409838104156389950199092688373107010344108346315580080269941922144096772881417685447329969015130580071930003446873336892183493405069434543470375614679181695238772189151034798920667141399145183559455138074358311273604554653541089989779647973934440826024893832398847361042883924635894167293668396102165502222472251781966399111088327123507758542617844375817926494859975030167274234568840878618159218883337837686155820604343209626997671048761813697190813565365328712435226767756281888318739771398743701655673818253933890579829868634663162596637647358985050382179288403393653888091120394821789313460538301403671002549450726771998692281362675144879187078156902624194276705457137051741218859415720772813811837576152404665654419830629699368826393765673463189632661314528985287514213125661171876285098385050690340201392152785087374949183236168498129959026230021449865875579485008334266414415861142017377716761746712034624885660736428908435214557385106421696422564019428964364159542850937170931164699318918830022430919586457157837901381969018440310216241969078049681915778084151297913465223636208893878957124659252553891836540711103638695167969798590717103094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27098388734991847698855393933857281,30830530399283615051696364278157828,3248480404358008888690196353545,353583896776798888393265819896591225363,52093929536524157817369,359588707746495767592581170450105635354,28559851264039846780347651235779105,2983740694593111372720779261350234558566947,28559851264043978941085557385892390,269408099157023010857464874322448136472502234062623272,3644641772358171363418626855466,2308629782487614741473922008970908514128428,36997502145959058812132676432302637,40891873363220765341772897511543342,265862394982954168886535065768265519669,29856964829951874786206165037912638,353584464743682867896637870471059149378,281816538377193826839723596556755276357,3723878398533908730527935533639,353584951580955029456525739244800512585,353584951561122601090581810463697343051,4991680133381109777697224823385,354245183993957794326849152608494522971,24502874167286566609022247913329245,29856826167367962083766625080087135,3054503476176499251293082943919993718313569,2308629782568744379888528690664498496017000,30506011840789337598627078824825450,521075364867022098677109364,30506011840789780320504644432990839,2308629783948037364619671061099467362275963,29856964820279139865504664390111868,2308629782568754283408842757536114598482557,29857420400348812579478538015904382,233962301564954213651421278145392120447,29858074087093430806254038289912448,233962301564954213651187057966533350017,3723877189607710771739761480326,30994037522091017587401644041540232,233962301555033768375663628940072194697,75275988057141617330591298964554473414024822264458,281815158975264327168581900466495165075,289792230989302851790598324310127547028,271180036964461581656105927390750478998,281811021314183953288591506789509632663,34401264523347253393620483181908633,2308629783948027463517798767140080752792221,4912451970867007538901256016544,281816538377193826396929646011731940001,265865153450081387399248813215248290468,34888101777375073651259213396513445,265862394705648344612942549387177366185,48615614190648504690301103221341329061909839631874112532517548,281815158995077412426246040418568639149,265862475835275876673440246468148990639,33103002145452433817909320525550257,4912451970867007552095396336308,281815159173344404860799685675424420533,2308641080357651632479820136886931633214134,28559851265248772599962280142049976,44785739436860976929011275919659706,36997581374121425610610668426498748,26936109651121710621469832621757119,271182714549567408672370972777689912004,54455112777958980424389,23853123972656866553195402505589448,36672854840491326993900825301062345,26936753379942138965160792841163468,26936753379942138965160789619937999,3644649027684030448490648081106,3644649025913052998207131882195,32453915507237153225034192329904852,5308427139790646515001352917718,3644649025913053013605127525079,5159845313771883211573554451161,5229169955971864506967905407706,5149965972564594554479986610908,85507971509219776392839296759515944643657918845663,4516296646167723597784045884128,28559851264042208053658877703492323,3723877190198438934259764466404,281816538684205374286563181407927276261,29856964820279730161315023095763686,15577564092362419610404890259657447,15578039514540277747539672810263272,22124647872710854139793449264175849685822739177,84046469741211138277124083515476416228747823289067,265862476172011286936547585587996529389,652583508372770722791318042276470219798627934906880750,1484759985806680734566151157740958848232116842340291312,1484759992229295328476936901707767183290829680346141425,890303138916322385283438928702860867893276887937885836279666709234,1287211731689061386545984753071077159515751818330378995,6228801275882200743690447647271116376580246248950595588852,1269244030291975666557491664586777901715683176440402677,513821809949334323628872440,27422946905149825990960749471699705,26773830569670458164952863059579643,43567665721489318332967196431586044,1236037830421122325107752851571675056050943,7400915134160051563749938580991082639862995709730649004048546538984193,233962301564937288689874613543615075077,28559851264042208053654481267593994,26611551472500956498200064340235021,281815159450642974103518793608595772179,244591987919674398055284646012853326612,3723878398533908756912188166934,252696047566726953126859544,257530865491645278407627546,244591987919657472651088220817162933019,232139290272204682120139548,40891873368057206489985558176895773,257530275105633184782488350,65887010150625506511631089732596156705984235308453672570164001,13045727517036719166927110706241671148081301497456006075173,305890849665133280562778919,291386101013034349661000488,305893210848409899757474601,291381968942300266070283050,252695162123011415068381995,232139290200129495896167215,286550102586670653609349938,36672854840489556052283616873845555,243023165270257634686014260,329668097554835390617263180515016446773,2177967335846102326596668059797540980658998,2700641055169211538073311732757318437180215,1807707553008008659808745263439079777145658,2177944738970193805785706687702470221632315,2482865656764828064956886404589657759159101,2177940751286186639161756131606429677654846,2177944738970193805785706687570525603500863,2177944738970193805784673669902397868610368,156867321990708182961813008440107209537,2482860339852874641898966736561160090293058,83315719020550332372419487709108740962804228428612,17841641623241780128881529313749215642328208197,303082807254476418970202764640230839112,1644360053834293279819031520467931030295373,30830500683885788332490530710000462,4516285765540217175348414255952,9809162813379557668365207738423880430771185112591521813329,30830530399284353119661683441013586,14808740274245501718431760013489873602369033044,27422996422752135257797150006940503,329668097554835392978500526735466337113,312388539307329073158672848823694070618,353584464634741726735062828236680893280,29856905399157844138796057965859683,26611551483382469574447648922145636,233962301555014423791446169010584720230,26611551472500808888218682208195435,6204293315465299296989840645484530951209755497927834342252,3644646608061215570974169535342,146231956501879065492346047602095461231,19148654842304491268918704703804272,19148773691801817583112870067966833,19148773691802703026828408126444402,19554352551978505454535710424961907,20527908211744859815270549311984501,168165110917787158138471672632567665526,160189824122226425524228060275923751799,2308629783948037376709519607059730924835708,30506011848043778176170189234279297,3723878398533656491556548154246,30506001937269170889504483959411595,2983763960869696148504714167550820810232716,1655301149383877421297759991084138260515146744354411407,29856945022911246148011396324299664,34401353679209778997006357381780372,303083537391511588601630890823316935575,33103031854804450847416890883314584,2248360270018290800717692244891,91601157825735335440541855567826191198075847168286308746400669,155294183933803935293382407035223673070962174858145,25022492476839017750872310673385108557008999330,281815158995067740428888890052562916259,15578613941691196005921510479270821,1301396637859751938071769429395535546028968,34401432907372293261343948778247082,253903155390880391863800549596955644845,14693182632880731159976455882604712551061357537463550835709956976425462732030851683249,112496207391879945482244676823769701351642450470757402611749810,36997412994933269685059221793051571,75275988057141617330591298965735227164328818906036,233962301564946960096539601562290131895,249904843351555391124128105038241076152,2482854356947600610537958117978543497417657,253903155390880393044806541060623799227,28559851261625537006045940329485246,20874689998812422755570267418391208264588071872,28559851264043388645290593989170113,3268295909090913988742438032322,373574903601266207319233476,138253748573827632040485981406441771973,3763488853013203693685460865990,329669314529122170660337743947672589256,3248457433439234608620227498953,1916619179612401810617931395933926134387658,29856964834787577992552119096742859,28559851261625537006028346532828108,82949406909137211506818492029393414046610234545101,2983742023821008110342037547310149835690958,3723878398533656487157964772303,141578684861917544822378289598755247056,25742156427910206165809501352958301855645360716909546720769297015699065221122889094099,3268293491239238730687069656022,494478996835500256833573847,2060145019191591904061881324504,110281812590238058420995431133905467835026518504870970742019033,14604483842678171126063670352778204,28559851264043388645262002928751582,20527908200861723461599677814281184,271179956122053063819099328404272190433,127615705311688316764887603774697673700,697740539074094385092100489495037676728647309941467627343345619941,18824324424095979590810715439764456,91802025081262227969374738406900675916579472156111817172849644,30505942510100884899464909291295725,227315350190570389196951915093632979951,37484279964356260222626800415052785,343615579006593158382684746884321711090,154206026144849753721635833526206338035,154206026194372191734505688885481444340,36997244631459968714779837960819701,30506011848043777960050192268563446,233962301564917945434092967102612149239,1053711998972627876073664464152440909164230584576644088,4516285765835347066117178299385,156201572177892427642247234356013700091,2482854356785351237229058749361405133067260,159526183283815438914518523382678688766,19148773691801226350413051112461311]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 668523106801445867237628133143005482178893204723705047163867034690637754846148537387242184494117546344339554638336229040214244158746965624875876301790150307981453794703364721916391642347292194533321602805142029214331647205816060656805039373770242361824719842556784892444433082943748927947061853949262919582482621738961798581832711516127654543022121152787610040928522489604750271259629384961286172916317401721466871025052032847619604334419135354623047786464701526631427839327722149361818501580074440068818767502177879440533438998532099757601686946702730740451975581997913211730688357992525430461137227334003456017093330857224444474175862340907129678558402861137041830480209954104626193934538032831286656130663833953549937819190939151576468604802442025086779664007523270617753782881421057300605753102213559117567138920123333502674396848328988238846750828586498834081423545311561748009132711259072711978236068670836300913096951550353958664103246969673664345576122095398911310947936183235667685505539767071676296286464562816842599244910827636756997105237409503187897956874281780046418389027770954565486627424854475299044505597656863402733267155432479008266663121873439175021870806085503593561627824451329447724385726291374152512009863634678143478121078501410430773803181285895520589924330478816829762595933687801611631470090291201786893409554755638316561123054344273019283347602855555311925378348265134094790374484547881498264813572043357764553416130696392011130487963800827343886912567824464226474364637833530079210394056777994612997685579182373835842584883297986015670268721975462334867183467210050523555849960863767714589404999111232569534275003488095556088079985203042376149488887215882199991518676059635460571223004109016552390387346590033412192493760771460550994350973056756024302173244498581645024439173192296505069724978317820113531947313570787746510066274116891775138427610372874247124851935479421490993178803213045664026496161609065631413637137930543325936695995539103062083862075184281312956052473450473529275131164185229553846484615382420360958332710788934595796803686036702150722853352789108293815515032244023121838097036286576348674317161898744438402166229043122786975745211779525570956488470271838377053019845495954012321123638164629398125945944875888081578168717667356421105236126793708923998260796914383027141896795728462785150167778390143515694552364650896167485592599859530396045227369073306909716343704586534584779571517633193067352158620174714154389004325214564956031408208797129704483368512230914463079059325990589273730106573088264688400808411579490760537693201042329071406572778350897716190436333574719063187284243388976611155251196605109165408111016023216363815444273880817959872591823047367737765193062181704568114383009417640532176213532372785470436589620557900491528828728657787291880636040932629289459868897407927283718567525826894208841796890180948241347834176782025116784732490573089358702375794829109843713371648995374829934344234327244881129735975927091408434516348237009550162085810357420222221213506694458931353837159041835856773419491734671722429762845506136309996739665691024173724082418316169853595933944668821318578381219914586084622287486260350265664896781606874909373523370734005407585521277434329507714064420425626158956550642088769964962854611789731498956447303344933648529316630302087445400557096026455006518627239841041824177688379590664278717062168310944653186825468242157839031968632522340878264932687993692596721583231679075989739770263759349936622147029003022624263507156117241888460476232940017123547291623237143964563028531462860327555675734274504914069368495255921452933391962187733150962968873289924803378093789739142601488070427484105549346093479465235718943526207539242711057709409466622706708190355255828812364894758009769128194867025114320785914217449319750971715390749082029861693790657245620990898164453136594023874629868019296097662062805563648228713692152138659278702935824434622625999985208976004702046952564501035100401476326252153081805348950987497691545660704537130961083904184741057641844369565983901670811142322597357755475629112229300138545050087662262591588213370723720158867799829695988441583951536464761356551727803732354015558139447264570986240149833102)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84046469741211138277124083516214358049290243281923,271179956122053063819099328406688109577,28559851265248772635991076624143373,23853213104339695100575195242533902,2482854357028670821786050003330399285023767,3307908780684068553995091121177,271179793743935201531046476143653557276,312388539069637331913352153700063974430,3723877189607836898926196855839,24442983471098055401702750331419789058543457314,27423036036831769076487460338373668,244591987919674398055284643812219458608,1287211731421191101324133714706046450190619342676431923,1017773673175377741706563406954774033830805179914654773,233962301555033768375573552548135998518,2308629782487614741473922008990699723428919,3308064747610334083452219364409,110085800313512625668065086956838202890286474878292223391175738,244591987919674398055266631612733232191,36186334530543126292360011998663751,28559851227771629343926026264122448,233962301564954213651403263746077135953,244591987919674398055284643813293200467,3676065969902116401136439574895610315667492834824921470492490856533779886572573788,233962301564954213651349196348943275102,3307929335227231365466130158688,225985959965222831388090661004582360167,29856964820279139865489271227323496,5268819102129108300886286177386,281816538654496022417107622021683221611,181245115454922399173920214842192416816532108350573,253903155380969617552058105838779995247,3308016382313696416625391473776,718439137437042217363320224131281525943129123093746826,233962301564954213651421278145123619989,265862475865002155865751830288581268632,30506011840787566422932642013615260,270827719828379326669132958,2964595949606811341971134629432337657053138165194027077115948786871284924575913121,2221528797427796945896215346076442461738152,34401432941222511394496344577283246,220660528963983539463371422983892341936,3644641772357612848886253524146,30994037522089836995798518816281779,66696020987952911049990948158321103244729543004501768382026932,2983762626854714975018361900800027652003002,999812545012223927210835572253728060613262038123254972,291386101013034362545902781,30505962323187766345569868097262786,233962301555014424824607958922659927250,1400961865891750084465633453931906459156453945992713429,28559851264039846654222670534546657,2308629783948027461099356543830505127417058,17282603822033684364852394612233443,286543756564327973703914724,30506001937267399876005604162704614,225985959965216787201858580607022568679,3763488853013401896058120705257,3723874771756197669667310638314,9188963385881545084297068306629432348376044781,1782773906576925186282236253423,265865153301526162914470069987051050225,2177944739700528911363247324142582838596850,265862476023458482222572153165522146547,265862394893822486057825371649246500084,265862394893822486057699270859680126197,265861908115989579975800157298160571638,3644649025912854795834472436983,29857420399139886651762124353082616,265862476023462105015173995758663243002,265862476023462107671541179965950661883,265861177790771803466624353880697738492,2177945404801304636727856187301150092432638,2177944739700528913782280167693219254506751,2177945404801304634309414252259334014113024,2177944738970173993909374987283536082900225,2177967337063235087839759460405614907757826,3307908781126934531351048033539,3307929335227231365467203900676,11206301889802518051773462012283980487103375091211309421829,3723869935315049426203943146758,4575717769086439512511479321863,17841728756132287564262724505987516044883268872,2177944739700528913782279645222885921395977,28559851264043978941092154455790859,28559851261624356414445013590611212,28559851264042208053661078337361165,28559851264043388645290591843030286,724429103592755464360590066445747950843391132462748943,12163153856342387330894365699053102343454982766863673988369,10397647096151864660444289520743689890497135667790121276690,80352591459049162707527616251227090744832972962441307863127315,658281773196946121792573667878291600044353434511519393949511947542,50358269073568662697491067184692162206558712950361003408227011859878778138,2177934768381001753992014385703995153323292,22124517204281469781004442167215627727972865309,81849756760440198737547447739416320406693246768423,4991683760158784831758849021224,1287211731689061386546633809990270787535718814485583145,2308641084900911383697794528023898035066154,301058688539916263495832875,310730685897046813864629549,70711183920745784048243440191797343325402248428675646792668462,334985658515640697337880434767216776495,910072695073074145522078360089149563456131605544272867985066300720,253903155390880393487528398829653038389,112692219557851686024660994286396595935455516278207337626604854,30506011840787271275027462660724023,3723878398533854619153827796280,70711183920745784048243440191797343322980854852437057437963578,28559851261624356414425221307569467,40891804031323239249105072918664508,17841897536850894377350871822550482710201636157,281815159004974888111431009471082796351,1916619179612401810617931395933926134158657,28559851261625537006045940597921091,923239141938710182344686830446867688728647753933722727883360965956,155294184048144127572158298269233914616670619178312,233962301564951795799655928293380363593,233962301564954213651295157563810944330,85177525062568485581105256242909914037157815410306065101231438,10421592329842795180566066822920661039597443260796604257618,17282514667380675093099473704457564,670536958924396322779846765914091472783676193068553633,232141652104034844913178020,76006649569377112296654539920760136329946294916518,658248429207992853314092488461259888157180087230116396980838602151,265861908115989579974286921426763519400,17841723301643827657007391731950853073779299753,2177945404314526803821774522383565289166250,2177934768462002629714474788175612868040108,6155190601164376926223397520010247545647360646210337641901,38569063398222671827417732833568396678190911510339134089696687,43794285031603054864314666610501721280823246364742031155140016,301058689080348218780292529,15577920648114447679479786546402738,267200943162263530756904372,303472702877926287709574581,303468718291134373899015606,303475064061306261265716663,303476244652788439943484856,303475064061167722532181433,15577920648114447679479787621979578,15577762182116979522171844751005115,15577920648113414607764065236555196,343621014930105834648010499690402485694,346279470921675666393818113810963174847,353590224898492703694789052642505070016,348937926913245498139625727931523864001,2983762630992663256271987810177448757171650,351596382409552259114435460867914044867,348937926417982427368627846747353355716,6155076824353397887471304474659521892747512916005051766213,2896650340922647679339621075617169611494854,6155076824353397887471304474659521892747512916005051766215,334985658654310537018713534160428864968,2765985239720465762285292811821830568416713,303468718291134373899015626,15577920648114300105522798823478731,2896611122368521564190244277074461902050764,303476244652788439943484877,145567342553499370619531427752894797262,15577732470347701203275365669377487,329668746621623045268075560484711962064,329668746621615791713157819933105591761,303475064061167722532181458,2744207168237486078079899021474211471300051,574718714466359457247772205927988504141330437491496404,15578673360393458889242213577299413,315962388163380734376436290538080294901582597307565824902690870742,1592428805719204153171602186059306706268441290311013847,15577920658995517997838588608517593,40641958157021214741905546404913003070998892994327522343818925863910610394,21203472482864847268063204158558912225710178964816138479488027825470019035,15239558255200493803089050753071489651508959388794215465449484882210510698209704154588,2858499497841293831123644567062983933498845,3298104387858676299240485000671,1604401426819970365473002893189391647068495984202946016,13069696702547188412276915885287853396939507136640669816289,2373951370000701136611443180919648373315043,3005515443005883680919145645600356836578788,127615705400823629322535008833461720550,134473851578719253198229512413651670271303238030823,130944535505462327928704462014719825384,127614325949353556275796170126236292586,1897362868589593922630913904747553978667549932574155344195554526833044791365998068,106870600011129304053063411280743637068100701378544378039047670,29207858387112193772855639057634807,346274034869416018297620851700554667512,160188850358557667965212006658404259323,22480506999276654560152608105548720541081277948,13470597561010530488873311505112994453633832445,16876866478933090743730316769760766,138255290165709318724937533567393076735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 272353989700629085030376374100115809876852943438736019958406192863102776843314065861241318184968110257018933735736617255991650815292080482442827786607014167873746752464366638647516309783848753423035568758420808990483550773765224295695382014361724189165714278959814494979098524108281432932140826917874765108519092331042168982038564653911823153688727477090653680201723236988567244448075637106109128814402359663170138299133607724349780296682293137878693343263691451983692910123854692327258640181007913873106250122546975692432433909459754531653786509922553270376838847948633076055103433067262229537674450971611799190780344702838420916116690187527175474493311202926425237911576313793150037088089205143783850586713518684865775777878443788502694296411615620498715879236361091032490767249788119684022892550494534668256817956047455478387066591655398465884529490356034133895609989921497390647345876760773710442185882777203261953630913305761687409570070164473434188652565775828686736950702171524282893322889626922199915026877586066662142100177202142482913615119306932944622362183555641568602340181803168017660852411667440656784519713374568296115491588578228475195023160992777425298368110163244111909699551027655610710370410357247723387483605720314082917259689332570947738173190446682299389197093900858760716673278382745365108833218950907138564457655780649102567109717871142329109905660071177369786000802049484335118211638292990449507165652014200265179315024792828723584243916235704529047092066209957288897958058048819475598505203290565029289693220837063035465338218562146539247626056126568516392810693405461588675636061529225257089687365352513209786786556407055482968737373919271819154523633740096702931598189510243797673620321991457144530603858020510573826906132966405967168341721491705925664984400213521764710357265665786417518469167622294795581931761452675447996622015120267207385108016868823093179427880426334779788093897556670530339084817153111253230383580285704308300096709162424814776075573139631774821096070176437157228188590084941157891799518338593751128984779454711002568082769781761835559080054497663217612885798634391729649159840346643917443932165626487982484789859842144023643573192047644572657824944119036773253200938799869366537744520853042529572155414164133398082891261559584962206082243905451330728268782124778912037275590642842985642484952580653834427955748300427290854671365687651344838024876085009186635134687504814972026879457010083527244578798343391395086316556768058530021788767503585868016111954640099193682059881354515203640889339557963549163030456440666925630508210793482246591848661680145506720424268194054257782963690666122298298546098797472937334574144575483231386321071686503270626387097674739735526825322937897903947964840501747088078023666795642709209692420770126925314329131781304802114534269783028524061952980907356198378629949133054302809345897647314698431426118290411138199550330590953475393444681652137576662185311524663365897114810130019601747981661323014601702028131414372922295668988588072311034089089619594635553863116609467586988627682957162483088017665470460259114709673054948147149526224615308091100237005958238350774786025201309977081600937532240710570265898254297088424841281456413652869349534289458389487132921439510304466717108351469213487745715373244364544912777437539748721779940601968175860071550982156590368040545690425489661737840061710494690077066409947517776672794285666804672152365883707505972734101145513223324878689611492499940873789214105400644845827341857622934268583916443508518952256728289854329319933139024195401540485543984981672057942693966668101755526598662583264201898759458717397720224358930315311776262798794364883450375588992644756340190402699500292543471664597395673740805174453121738809913866688067444136018057368596259372614830172464977505058272188628945865302313728851098993681938093813424738311980318772510308477538518827884)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [16876866478930434412583702594328064,16876866478933090779767909881746945,15578633788628885862941824628823554,137591406522745197649836579266285278724,16876866475307641810741109453231621,138255290195401745484047430677810157064,16795736839311477063959593177585162,137591406522747616682680129902701188619,16795736839311476937858803611211276,1045464417281615652954695630526437543876109,138256507298468143816764696017460794894,1269182646152733881498836072890059570591591292916471311,137590676167827743777499720219529582096,160188769228921674161972842298354439697,16308959006405395038745242091656722,1132597307789051034149887868826840098936339,137591406522747616682157659569368077844,5689246099648930429511634168960618722823273301666098058776,1132587337281008421765768969237196406527513,79950268463704930585994855351398051259088258087448610068338202,127620086995587826416898140678600005148,46606279510436452104815438319686164085740976684451641394992669,138256020520637656177034820248735847966,1127142819329143778817113832163868994967071,16308959006405393525509370694604321,1301378026395864122297204431793505417303586,127620167996463548877300612296314721827,3100767438041982081803204706927276407047575714517230780363843394082340,175077936066170838523356620531158034424561750519914507299428587722470560437535131629098536,1132587337281008403630258199284341434488361,127620573773418313024060653306746508844,270827719972512102903223853,15577920648114004957622017517164079,127620086995576943870840137235740759600,281815889340080464324028177186423051825,9278237145408149440845951464763231992889742899,1544588740580037355207428310625936332697456778359707189,58752814671691431942425016411736867101718790169623733143049211790710871606,36997502142332281569483576286910008,15578623900826229431343642164336185,2482865655223315409013978719951793667708474,252693833110614043476891195,15578089038182788479654707854743108,3186817240631156362669094898279003934877114778721645766103777118880631628678764102,6155190601164376926223397520010247545647360652807407408711,29857420399141067405472844320511561,1269188858605160974472040293789284936149983980704765517,1511628229052522732865177613014182207236193495582774866,15578633788628590642820708678735443,2588314512068462801277246601386585964890223090856991515694832017315436,15577653234929713199536579652261488,10750222441457939003020411882971964386415482609,51026389061939953190624097744476048937809976943721740985145080,148890736992190669739359891546927273723,1860309399923036065748381376042376065190713795038196957530880814435108541922645807,1045464417281764216648745344814714330814256,1045421211773243024222910022063176600786739,1272167032451513083565193703969807255720015440839710516,19554600181095743986198998014760757,19554600176254137119029565490992950,154929923610737113194678498808761682942814644082487,154929923812190257317157994388996840164483543603000,38873884480499903567451669219061248972896747278861326004836560770752321337,20203666956655233013668983580137275,232139585420114260056348476,2308641082385991632884276460399688366167871,1916619174338955504212378640140155145426753,16795736839311476631614028950017859,2983762626854714975018361900806624721770308,5796994117685310853201170576768044321409308200944988688409232513963852,38133336878714775368032031781721936,3723874771756197647669024036690,15239469292494108733231612145914176957497182326218478708418923330069895469931880880033,318465131516739127717413209927216009426557752573863263881145706831333086992290,11328928469643359005917489487061958871249482043210754168745,160187552096171313616864299506807084971,17282514667377132795714213727180716,232138699976385526247724973,232136338793144091425118126,5591223256812325460342810020922903347143568915448605972399,252693833110614042403149745,22343301125142692683690545477231126900975508654556543988594412078923469713795011057593,1287211732179710479923003828034530023187665664093722554,3379659920213628655095360744835357579635440166602774474513709713760120481803409349,750417173711827043085635152350397351189415951134354000057911941075,38875138132831877887433319019923739467705804740551510787365987940437596117,160188282451098440076962522309353281494,291385510717215193788585943,5909973345827017968237396365221330687251210511067634472942,742390593072343414032980463334308299085461265693808623,670539882775121090837263189032678856446055489704302584,408133544717281168776067046851366956169806507400323788358837344255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 278850742535956153054392636758780880557214595058628564565463465466958186275243432325932129597639929976897909289441509482423976703783369536508668359824870604865822647153943802794961732766880526508176654738784355692418630414840517459966413440449913321362362695239327318835338650294105845435947015623414530951730512362274883635994939063800651253358426055841236807476732528361861139350813492652750165791764031128454342191236038128828516588832210248308923988498542380713943247594216317943441863416472667978443274185913238484436660210909877007562746729272298531814010281505854931101952941806942555308621681042833530947440666997729852690947262016763900040350047150487662892019741524197750970212601837793745454497870102469517020406106906190478341717279638544404187600719902800987694656082878623370699147418060803944184531270577496430179715555810480332260599994266432342185667098318629262170272596124735699221882313714141395964226061285523963232997940033443297620566940436756595028449180804107312364286620158401920267700724882968901168237916823572491258112896420435064913233288305398486824707693245014148653200835218597677596023041432772735855349431585097323961503549560733171789346694561138556015652066534070397873776297461195405863047994236007972631277570316650110403376049194858127536965672524433007181333077959710341142608301470779135550873794917921304283228366189393658884524402533795650324106154721145294589163893676819980214599515408743773631779223489010651354148492221499788282243968363701177279298361730000535368571024302461001813928958752757182613185447716762582620236404347452334127274802548164034564015928459169152753217308948797346305195082288415352789072991083288940404921089925844514826825835450095767846676181421556390979181727069141178047813624343229328177907563877369154739358709174578017898612687083255304458335090779072394943241718233633710994828303227506464741472366010834469455994938875613166782692176343241582123670647859502917175631092624011883935999873796401710088121881931526528877438764786252141129695101334464873277763426245146819647632128236179239345256968920418265818496612594686542498029681293388248729502895816054562294838658648346277001213200554839380009493375853511007595178251229351667450153993499318297597411332812900287237373878418347463665644810874864029966164652716883248368364766049697303514902684524361510397487985681862578350257614300524326405113158940549828414035285555059869229562132628953901804495457873757333968559765008080487643746228029804022482987795657900712422058959661945813482404443231124963619721015699746532290729866796205903874122344851320227772824872045466793488357741940891454935723460244207230704700531309316485757408340784479358350702511193060038677286495962013393773362041999944537090375875939974638986640390488155647248061105740683937780486189009039431780322982041141907804553907843815071997632740963190992320832994672637874985718474005816153578158192639458630167490343168562887159037561138341488109150045884623035551954389341511472503814304574117193970872404812953771618586358352516708022459454343146814347077978561911572006000327640505548391568526048428225880473253509216898722052621987549393489975295965926396116758453430222512859154343101833068565482)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [233962301555014424234168026778808653902,262368635093670425654204495,6155190601164376926223397519812150539599341270032510359634,15578623900823720674149617665316953,15239595305954730469172166477868306164104594634011642099706463987618486788246856636508,17282514677052671639601885577484382,164842446616112878970634533546386004065,206045106109536523764708138832599292004,291381968942300266607155301,1860302161371427059225117978249414118153983709687041947528153952080420565084641384,2308641081655805080112187380590296637380720,244596126165115664689885178812637288563,1101563022653476312349036138984635931440428693224593530,1022707452893226709132551714308389847232986994201604341453922809036171439532111624572042844287,366884209351304159825656463230557493376,34401264526974030852446775298758785,184524930304263028914206240705065078493933663950979,204716690024226550321908722216968263813,10660888792234837740419288690695573780092688519,28559851264042208053658880926193800,1595421960760154834818245661859049249913873940082694284,21371818367452494936933181217182377249092010561513001379324778774715644584660050221202,1860292210599226612128049570121567924119884164275110572059172601627807735804336276,138255290195435595703441676737622579349,18174940631905824331300416838342814,124841914806479771992930989596799637820794742046555546785609310313345460382293253010069686,4708188510244194548890260870500316172715508694711804205240,16771472672972515814516763141160202660834220226,301054556090855607991539909,301056917274132227186235590,303082807175244629383331677978736203975,269622189632983265846499528,232137224236872825233742025,252693833110756980525373642,303082807254472791897596015572280154315,288963231859351072152754380,4892646137836059539611004147917,291381968942300264996542670,291386396160943927597209807,281713809012392981038110928,281713513864487801685285073,279291235006480741927229651,288962641563540713447102676,36672854840491326939714692990671061,269622780343197358037670102,288966183338402865681012951,291386396863542852862351576,127619924657041719109114266527243704538,70891393844158817087734412623035611089279289137371,10750255108565731320584225793438893330331343068,7400915134160051524835630163907105246175916093113447761614026858305758,127620086995587826415781109432547023072,85507971509217781658122482750024772675615223453921,138255290165720198762148176443528976612,154929522148317561732564778225334388658472612010213,1269182646152684875520195008942364095095794136278112486,1793605919295976126628476223290618857916424779996985682249753825528970356723030247,160187552115983189948402602045277214952,18912295184120796109932223609167743873107368169,257530275105507839383181546,238186723059061312146381035,2482865656764828064955557230078091671378156,303082807224774320508090940445801060589,15578604088950930568431261702428910,252693833110609644356638959,2482860339852874641897637562049594002512112,303082807254472791306291266955648178417,303083537391500704874765049896170952946,2307752371927474802999896840435,82949094660580842957392059693497649719823527057652,91601157825735335440492848260200490667739559263996761010608373,262368339567377115695290615,154929522148316897280865780304645891159204778219768,303082807244562011681868519968658692346,11206301889802116594803080313252232758424293262350653593851,2482854357028809466231352054060208871184637,1132587337037579892438034253717980603488510,20964039983582978236696008138491030028507158783,2482854357028621299345380676254026157791488,127620086995552764025237423034246633731,579266018874941813573703561737455912112574991374939057989649701124,2482865656764847852646436706561106517170438,8653734600117043071814683019734285620017633544,5689246094167942417705215971245360355891665246780087867657,79950268421794909544685447987542411941931927386542840995748106,154929522148316897118566870048705950618149025224971,2482843058347268212313099011819305986693389,1400961865891750084465633453931906457913357092866267406,5689198200758796445838163806702281048325411649696689559824,138255290165720201713717287035465111825,1045463752667855474009148209997544517802258,20203666945772096227588765443430675,2482854356947452019041860621046834404530453,15578604088938534284338534338271510,1132587337280948976462710295222278167206167,218944820214664609810067472143117842075221597702854209042594364981266490005785,301054556090855607991539994,1269188858605079294075988700907538129600123704959310107,148890736912883922619241728600452372764,154930280373653647159753697980638615178516263868701,156201572177874290950453304224286513438,2482865655223315398130251547903475255875871,1382925838579429918335375913388464462820631146513570080,5909973342537791703467521573372833346290973891308609870113,22343301125142692481462971493583187252021621910474394518502788033225941081580703848738,154208865999138351215933336724434852131,750417173711827043085635152344414526737977606329988904632229239077,721433388916485790432708739820706416278933799654922534,506637880144042746743131670688425364878930198288551425166799323930425136781607,15578623900826229431343642164336936,155293827121873446913620377949791396412459514861865,3379659930483494643671768038557250078374006582666454713853082825730048703930571051,1045467740595271368959667267639367120984365,5345982059521857283241536451467354959781577692011795847470,43567834089803192414043163668355375,233962301555043439782256559363097139506,1360835525963639462049418502235797280373860407778787785448609368900447036565641888957529692494,210879138269633828599004987375358976440857400039110809436232468116674416471915027466819943,8377999082247637404124478191738014257318302497047334220504152453971971703669816242794161170913640,927985587997101245227723167119983169388361994788247947,6752628889272553057208676278039877925916361880525354424262428198787283145811448788884467848131003208362465791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11731829846245922207235775446155154054617569540316142870308753167755151611123227344113469753538592198776905879176019435525774554184274569700255624327412146724662029476061051134054167474661901232434753898938722260789372178230496152435870100342127103743024185206732514930087967912309834444433826867952431436311052433015572444676817329680132931175468650688298649528009759343773961340318425480570816561194346946039701675299789734208408388560671989013019102251750577002854226774038635978268477512829957411339716189545978665154937893448468728701557433758519246379278708525424673225102721204477834115948879045531692930130448979912634643321084162368055039966487276977276459761792777997839799453256269312039917612686627335829130928953116396360229596267313388351230764181441645173887594677252113367373067647638242953966393832196895577221137299315549243709639878981360840345023761452094779113266083454170547149473572570606372387829216015839569737006440511339742970198470308803105387497667995289470256425305835799553313521412761939418132584095710665806575480217814290424592358108440443091855303513285803281828285248192614726445621247083706724393884773547955448705712074248911415380247270740640472382595921620939525383724221290242288191727927930625378558177788707976482753289690048374732824864759377044291422499965774928189090107651967888660383312761071976041753004371759021553410292985706034324769914689370817799098688044753347899999300605748110292743002706577324159934571280150003640363241960480240085292469342061396570416615990214019284363022102850706133283320708117366986589417592638763726495586112302176687097879976545457761784759255021930330687742160946199883726737717096428383038505727460629540497916256419742399077164282059956681855442947802233754558035348418023749846074731311433044176324882873713239825986472050597044306458008636905398186925484297293453532646070205165112271464726779896136083634166696743942235726507881335738286664116090183775856210018011236706374835600298117669660977135538993077355451820333676784217351825731737659564804708965942290417167947094013130863362640498043013201788062609185316710350686431140277794399440230744343510779655048534374747955060102309838979344768356101510441689020379236652695787564661324133001986558013685553523050450869736079831612727386949028822580519039609756856190165579079272253327645306192628076418969719133401682339654258738215209799376293505600167676325961156081735550346264117811494356671260836574476503399495530607199223446369767352767568555727929556862318074568302090843094303299437665367789705837842964182137278987064157434946490320619281621159731549083705060867532058545758204992303889825162251940172895049478636664439814221924595764640059798184251292057266111320645101589537547599731918219099973513197308105447160089315914078492556963021417524048685007860319028429561702087938579324240258185783191866301297321889282768419554623509040666015005733243904552399679619409199346771050105369562614283484535496390103841822596595400325521337553206992130647253382954005081372288220020476572774083422002024186094789616398854072051873533864123297031288484534893139503424729839119681912747819346266884015105227028813874475649040756163316654188902382863690415168191449943112668568554392020813402112544798169096325828338247042836684932139000472540905035679770651624984069367179209107358065018757337503234985365350271591272859185090976196764915279146119351141082284512886326132532258883448855735239255637964599507095434572046426108071837)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [679523733562905051560065878575445302408597722825234944,270827720116710867017407115,70891393844162140482272153640525447465540773747555,8377999082247637337424614742237041729764921670073759442839150858735203755484033016624272124255080,1034939117892725411597357246118429547015137191613861057015638865831248476187025182202731273149,160191284643893236896667793447970675646,140913745642219922207949406258995174337,9456561426594257307951669118870528234642054084,1138031855151614673281291365553878910639045,1312287666875149679938717629192786252143560,134466714735901610377208482147593745873214161558474,1269188856820927121389736354312955635053413921685248974,127619924696686033400452784195071646672,127620167847892601272452399690691156945,1660169098545578247940785770720524946806955883594771789308902113259850356620368856,38182018605172041885338965278673985852758635909198383757714012239239411587653092254497514877006026133466702257150,11147964628694134473108836370356097825453163755160997813524420327833801599178356803561310686125055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 97056794755760871801476123810157613965372581901371036065216389946192046036255569351143233745348722230146238377014499759138878434342082356177034535684733991926245623185788231701792942879342852942144264141166586566981018251236247212878188610742537713835156652483941215662363127283762431557118763787503882965416549977813895948972947689400182552470093972935679089611006539621731864584291570118601332512645512541153303336831178298868762875268950855422306368574726846890142871971940645226559943427878424547504976773013883055253051086433871520635357839674527494636176196222412458050737263994486953120540405497536649990621302409275469359299098970310444520363113716608894428550217131333400546428935662895190352871593711992750710368905290201399065164378807847889900052988650908814441147458958903678514034455161897779084355997160036787091352703712040630550404277307954306636212141536491591193821111251708912033148208225534576613811801250971234522450601242626337796855333884529903024347558195442367936730848498835218450743580876460051351179981432448960723054940797258622237884255028147103820012980802690802484214896726613437697431272507629315813527265422668121209631039094376709341255490200644795445122472934840989331989260125690915570491752634431627525668950652330471623675183064163369657645287926753076385664506686980579958886634241607237490439949180914187417619901326668574821682201935723435638798756870032343656836518698534806358632091015191709059258658917469293479840376370476711258887722717245543125910998258297987241903402422432707128326962427465790227517561565144261141477887821161870016989783250842231336887551103838091453064505119442067428745711436663757172296327143941290392059849007631343196684272720364438430684382569683137071051587235462084441477888931930892536691924197596216329410957971799598306038476287661519116573357640801761980696962684795927316182242326947110208655322866045413836780623674453097106097969816450207337811606241794497676333337221091235265215404875530398497791947258831058597866520683305873610025409383861652846255981608282316435241761300697276855064035338085407162955290939749470914308144966759572716128942891308933177898056980261786053097038683344803584028143857514943284569247714759185938222281218217906164760841206660997495463798424543272038649358613236622297973399732539341575095667772000748539913664681949899925095459444270807498741730840431451530181464692268612540946063481311023656458734530264206452581521117923864669597057084350905506128428646036746037867371614772161563656383019548265038311457056700569491834960214076934363045805551457179302219831032712472145828201089615729360009857030350358057353591265973303205932325886150225569108516224426787141428513798757906557343837689324935449399748891321791789674289046295722969985562641473765640151680352807303071856647597912072933402084394776245032771811453064261482850705086)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [18418250380649432011517205115313236,50423615649869099584059680444780357809839985452572557032037476,126335341539639332470380523207816106813371239210676398561479274488033230812313503821569302,127615705311688316764977675767245085975,15421794621538004451950747461891614601240981906313230564936762873625133527984895008024,154206026075505757196727593349861612826,745380460046913115322737298795633361975793386213350686,908412929283954999917886624537921632261704202431268826199718108452,154930280373653647322052592517886569582778570251557,2308629782568823608051042810886903964114215,8478221256264005116214375279412485923231667209434729552354890610532271262681253812233609024740648,2057532671439407642649567387433041053620580496459275013218126694561693039869367406423789641001,25742149009073538028505918596370843094982747869812195161887531008067550154600273681715,299841939787457564868877620,106870600011129304053063416597899009123008013038859986175860021,38182514079275646919533014289389162899909470336463277861613214672588584047843283462875375311023517019204640415125,101247101664587619437907696728998354088332953106204093676527031,126335341539639332470259196862983508966304533446352627003789021397762662505791491514932665,154929522148316897118566870050181545989275294899643,2615430798945521690803982831222282796782341613039166306558085240987070,46606304003423418910431796512091783680664190999482942534196672,697740538215851981588123787947679368647343296950245140819780050371,1860289496279951512708231602629592202081998739857095990838236333873337589404114372,589505294031176512899575985393444130144322739551771054560950502645645753249054225442349815483688213997403171759312235886513557779066602077721020615276933360285163982246639607951630839463414560379376603602431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 490431657018441154346365561373982193169354482483976911683948291505808534299828911499739156770754610493363172013619881024085836848253563725302113340054479777721585614363969643533959249741836815274536402366515058600340728987815216382473409229649703240273958731720621581702901581198295752317593353834221439509102130872278856680650006819489262911767212989865333972392504446546649913352432057043124612144689680042966772849189350144629779240814273738337955198882438952497906955350919900667737076040683639601983074550516040160734405483204403014734630703614768423321793351162816678744460011082426780051284790267952466234076064376625760203728991721931259419235886119257719520065938567689016293089445080133484487801273229824269025751706867791282467983903991995335594135883445757467556264712145012215262852213261386784141352020436867192427855579189218146263610016070823026307743383520268200002487316903494042332979679593505241332338931565734709425248551118851390710844894842746336806852913888760002923285866253601424605672101704770599946044163538342449590160923314709559003918270441874363704114512841124250294228115777251063822016632315663455578276990002389938077592697104973513676133044783407599791741604383191960461153947817458029672545507773296085445774159294781137678150054279603377544865790496317406927480037112128363541478885925392066601940520608825782546371974935659612127478233247531755179423422894533637760922271404990434815243380794881552653424520070456405281949611041816054585457001753657754288890023732177503723042932470650067999463362169140647017488065326466958313674854292040589832381350174375276326583361820259222703314607768948795847202167392478840123592761540286920691243227270009492761863365423219431752253422141885688522753050455223136541032850336954396253543036634523837241439336153403194733664442875115003613260328901466670759056028837234521462166246008714832481432092536318792228457000968040153218029394567165328748428182630577743985927908329405602125055813002288902838756808563866297767458838125414834121768456580849514487988114039100424389350263312872473610457155181196591334994177208241764516734642015483780289804436509002040746736294540785748172052336347112089064795293536381026347229349079072714150311720732142087494138832617555512730237262198227516642639115042835633775410497208151798194236017772084219694868105121953236218039250553330558606842551637017029258237255365679032875762209742462433888932672681826895608856698662368895720932677770496655742702465151410088755325903577180015938011717007308893602904304993783216927023883546478051137691003693491163545749090968456414937560871067902907617519038774411038712948341063287969314988906045253800301698012903047081421877961565147894155804610942659815724371478493776014277025250847175775137167650590709043562834404355389948663218044251235268534424815561849199324120932899184141074756754141534354626422194716562656)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15421794621538004451935937117063416621863346367962966920070394629116805897879176716115,15421794621538004451935937117063416621863346367976925923396735025556019962526254079911,126335341539639332470259196862983508966304533446423421022717305955183222908093226557743079,1034939117892725411596363340701560905451966737993145266508498205374977941298924750736493486078,1045462419788609955756028907590643673899007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 262036671608878219274584153547216365445953663506532935607009868255640515011816344544941675654465510090950988323528032393708026948547321234346056007656701133010108280085511446933840774382540316451239389034391313900383748836362683663235093533726891394675089263413326460780033191173149234682406528679625662466369867744560214209519179548269795109704249367864227612710989693053828134224922352845683360078654817905573377652574411916673557006545341521431588700448439717704347218940677793635363075300673841641180530248630124235425852870956361250757707529291391789634428959151819302638096391339050029258048901176955136167165090417153708882472116439754862315315443825091688441018486755581902935021385232616785259865553894795686462014976368020959177448111023084646847437399792165396395388718496031273275850722621705400343050063851653206510819289917734609052227170448922554388349903675164352454088397599671325842059032248148728778211871112027825580483636627333183200899694765900698203593361822792578674227450456877627800653761266337768845273662710991227235154441649020717268590467586553024450026563397773323038871163337625031653596857342723763074350774097222593667088202545175987810312219483966727213274548776431622627696061510766005199420552737004588411307085820094369079317597609068812472603816958554613026073898992590631905955740952486620925819289938096842282942475534446096972932797229243882441284215824414566330505078451125269914270728980976136981912237063528448874401826654144644828942676902914971093196107376315388710277313076287173815056315808099887846597318932155452728625278483217023058876458720605611554057842473015512286501329139256982718075725077393583260379612968805006281819014991453677069581870882132015672510232817873664550606035398364048416442164314265474117012216584661981434916337503772152853873881865918216389694286191821295774042046097705547250770414753323745403766499122423928943872423238125572379023165701400187682151435336938251431640926677661929482934096781941606575380663772753947868059735886790616487764261110848755823708929105747753024555529622041502411114871987466737823061305127685875995545157827566680560184613299656047017130969672821329267584347689801234895084171965340948901735719978718057395128162121791953069184096896001704917559914494657330208381014692192769556383294813043892053967787511619743008595960629876170951284823696938514314897269361580822592581997022901770912097737270249921878717168492118503195373402198419490409552144716201683086910463739126694247933277657742978775947147582910813089473692305398159534307747742468414903402395754433410303853643610031690598720524209171091965551665584654592486439145431872170696360325771785719007882623172515689417182893048441881108309380328213450674000146520993120221284654803680645621349442193284158340)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1882543288761963434074211073860280349348553023432979271205502437150582427147673729]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 130 s8 8192 (Replay.Compact.unpack 130 8192 62101566401214986470294374313554804595033306835112761709769478351499849479842144022554382929760854750204473659238095319310055506261002134846329069163045184704041720710301929061880193654609059981556806650781508233426764790206880859313022277548984626894434986633361963684247463891971623781930889758116723200260701725712917668298700205440239143581180305254669568663196955056618930652265597524989157282640198708592400728481970668094993520467710351870856467768923577574263209020590739239052638912690375672996034156928516825712697385642943416429276624799226654758653805420658695949733173145285236238530419285271473426582955968325717456280254157580501552736644110638425526746550445051584442435656319956959472)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699973512212142050631869534921056696571822924812268072610365448 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))) 8321
  rw [show get s9 8321 = 32566525340634699973512212142050631869534921056696571822924812268072610365448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699973512212142050631869534921056696571822924812268072610365448)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699973512212142050631869534921056696571822924812268072610365448 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699973512212142050631869534921056696571822924812268072610365448 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b49,b61,b63,b65,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b49 b61 b63 b65 b76 b77 b84 b86 b96 b112 b113 b125 b127

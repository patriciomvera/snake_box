import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501)))) (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 48930482233353)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 85216110813211)))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045))) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 35736342732817))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101822022495500225963294736) (leaf 70925010083873))) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 54428308889603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4374829) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 96211495673895) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98414008639539) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276531) (leaf 4358451)) (.fork (leaf 99513654517813) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 34638307647519))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356260897)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4309317) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 47833655336967) (.fork (leaf 56630687883271) (leaf 807196751205662003570263212038))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 51133264076821))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4391253))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4325727) (leaf 4391263)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 53332555800657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 61029942616163) (leaf 57731273482279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4276583) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 70926621089897) (leaf 67627415068771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 62129722712109)))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 61029808201775)))) (.fork (.fork (leaf 906244044492249402425135972398) (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 64329148555315)))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358519) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66528305946681)))) (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 4235779) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 4473237) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4456855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522391) (leaf 88520954929301)) (.fork (leaf 119307280507029) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 103914386186389))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910161) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 124805778268291) (.fork (leaf 99517413499013) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015105675311) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 106115288719513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 1089462195056333739223231561784) (.fork (leaf 4473273) (leaf 106115557138605)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 141304358510783))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 128106595147913))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178546321)) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4506065) (leaf 134704738771029)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 118211661586583) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 121510733439131))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4587997)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 140202699514015)))) (.fork (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 135805324288227)))) (.fork (.fork (leaf 135805190037671) (leaf 132506789404873)) (.fork (leaf 132506789388489) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452463)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 134706483716275))) (.fork (leaf 138005287166179) (.fork (leaf 134706483601589) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857179) (leaf 140204578857147))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 141304359002363) (.fork (leaf 4465183) (leaf 1262776220732490710621275799678))) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002353))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224686273)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 98416558759961)))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000722780211) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 9866182672))))) :=
  ⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692)))) (.fork (.fork (leaf 16107044931) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (leaf 21543125008) (.fork (leaf 22348431376) (leaf 22482649104))))) :=
  ⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690608656) (leaf 24093261840)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 29327753232)) (.fork (leaf 30133059600) (.fork (leaf 33354285072) (leaf 2236563))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 50 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3530899))))) :=
  ⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2727971)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3530915) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22348677166) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 30133305390) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 31072878644)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 24764661814))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22348890184) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (leaf 27449163848) (.fork (leaf 28925558856) (leaf 29328212040))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 21543632974)))) (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449213006) (leaf 30133567566)) (.fork (leaf 31475744846) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22348988500) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 41 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 37 0 (by decide)),⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990)))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (leaf 27449491568) (.fork (leaf 30133846128) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789)))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4227349) (leaf 4276501)))) (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 84114854322197) (.fork (leaf 84118612418581) (leaf 48930482233353)))))) (.fork (.fork (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 85216110813211)))) (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4342045))) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101822022495500225963294736) (leaf 70925010083873))) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))) (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4374825))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4374827) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))))) (.fork (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4374829) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 96211495673895) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98414008639539) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4358451)) (.fork (leaf 99513654517813) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4374837) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 767577834835439091427274178582))) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276902) (leaf 66528439902263)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 34638307647519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356260897)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4309317) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 47833655336967) (.fork (leaf 56630687883271) (leaf 807196751205662003570263212038)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 4211015)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 52232104534087))) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 827006209981051255051862458382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62128917192783) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 4211027) (.fork (leaf 4391251) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4391253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907539) (leaf 65426781003847)) (.fork (leaf 53332690018391) (.fork (leaf 66528440164439) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882121) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171)))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4325727) (leaf 4391263)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))) (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (leaf 124801751244899)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 61029942616163) (leaf 57731273482279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4276583) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 70926621089897) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 62129722712109)))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897071) (.fork (leaf 62129856700463) (leaf 61029808201775)))) (.fork (.fork (leaf 906244044492249402425135972398) (.fork (leaf 906244044492249402425136169006) (leaf 906244044492249402425136169038))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555347) (leaf 64329148555315)))) (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358519) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66528305946681)))) (.fork (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4268551))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 4235779) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4571527) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 4473237) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782145159) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 88520954929301)) (.fork (leaf 119307280507029) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 1015176725534081272640691126410))) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 103914386186389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910161) (leaf 88521223381137)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 124805778268291) (.fork (leaf 99517413499013) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))))) (.fork (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 105015105675311) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (leaf 97318390276241) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 105015642841239) (leaf 1084509830362486425114991837238)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 1089462195056333739223231561784) (.fork (leaf 4473273) (leaf 106115557138605)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 141304358510783))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)))))) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 114912858284231)) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 132505178595529) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178546321)) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4506065) (leaf 134704738771029)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 118211661586583) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 119311441764505)))) (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1168690358751333830316596461656) (.fork (leaf 4473305) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4587997)) (.fork (leaf 140202699612367) (.fork (leaf 140202699579599) (leaf 140202699514015)))) (.fork (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 135805324288227)))) (.fork (.fork (leaf 135805190037671) (leaf 132506789404873)) (.fork (leaf 132506789388489) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 134706483716275))) (.fork (leaf 138005287166179) (.fork (leaf 134706483601589) (leaf 1238016210762704572061983604852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 141304359002363) (.fork (leaf 4465183) (leaf 1262776220732490710621275799678))) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304359002353)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224686273)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 137998441078801) (.fork (leaf 96217535471641) (leaf 98416558759961)))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000722780211) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 16107044899)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 113261375242286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 131953610063926) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 13422362691)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692)))) (.fork (.fork (leaf 16107044931) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859)))) (.fork (.fork (leaf 3088395) (leaf 3121163)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 4071435)))) (.fork (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456))) (.fork (leaf 21543125008) (.fork (leaf 22348431376) (leaf 22482649104)))))) (.fork (.fork (.fork (.fork (leaf 23690608656) (leaf 24093261840)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 29327753232)) (.fork (leaf 30133059600) (.fork (leaf 33354285072) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2891923)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3530899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 4071571)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2727971)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3530915) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (leaf 3743907)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22348677166) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 30133305390) (leaf 30670176302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 31072878644)))) (.fork (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 24764661814)))))) (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 19932905536) (.fork (leaf 20335558720) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22885695552) (.fork (leaf 23691001920) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 28925493312) (leaf 29328146496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462364224) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 31475630144)))) (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2728003) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3121219) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) (.fork (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 22348890184) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (leaf 27449163848) (.fork (leaf 28925558856) (leaf 29328212040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133518408) (leaf 33354743880)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 21543632974)))) (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 27449213006) (leaf 30133567566)) (.fork (leaf 31475744846) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22348988500) (.fork (leaf 23691165780) (leaf 24764907604))) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30133616724)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 24764923990)))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23691395184)))) (.fork (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 26912620656))) (.fork (leaf 27449491568) (.fork (leaf 30133846128) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35421459800942293979137,43893531317140859200334999466348547,29856974738307892275596510602104837,329669314667782341886561420658827857926,1862084285640941804983915515914,29856945013238511299420266272559115,249914984625692740376979467474434691084,15659842670925289361162544214577174,26611551472501694385986224773140505,291121621571191648023484479724003725338,289787362923792259055307651535326547995,2535586541190792238241093783580,43974660955555465882030788471492637,4714380351965818014967838674974,204715715923834479875035254791665913889,252573765106094788093570478387890655268,180786690887054981592196098807461842981,2795589178279578608743152335584827031729545696354209435689,43567507215594198805125342282715179,252573765135816230549585931142220648492,42512821916204311943080085215842349,180786690887057399296261342489443831855,252573765106100831984798803976665862195,65041907921175605201674990179909239969990794612791,32886730854116157514563312765433374896712696565819,329669314529127012267222960764056244284,2177945403340812686520137377560824216293441,22068687851214777970012097658523718,233962301564951795799709984695933472839,204715716399240931661029344854877540425,43567269502090665129625028923592780,252573765581478272060221599536183152718,17525824332698954829484502415052882,196739373710084838569004015051107209299,180786691055414826934773596026428461140,180786691055417244786286724495748370518,143572283387420077274761663656783253594,3169205089899514502266808701019,139864739932,140940972126,145237708895,3644650234838908657026756776032,252573765135816230549585931148931764321,271179793743935201530920368754601496674,233962301564954217193286210091148644451,42269670743487100654289191162679397,26449559607646075569163022626820200,2951377208353343733151826251881,149531234410,129667010667,139865002092,149533528173,212692057483959033993285391561339703406,212692057414605377573633345066795798639,140938743920,3347527697054309484932488564849,129667797107,146311647348,142013272181,42918648374063510722972253082226807,3288099320137791868688260272248,3288099321908733349556975439993,30507200271690417960916900147597435,3268289863133344097525284802684,26854801702185222375792807223038078,28337441763843861024896,303083537579696611855188474320744878209,2341300881777161219535163002824500014649554,51227231680807690850071076879923347253896257778512005139042610,187405197771446109934424437,212692057929625910616795628322530791887,233962301564951795799709967101868380625,329669233518336886060441298990878167508,2206991148294064896001969964121238533673771585601999573462,3437801330191091975773513541637224401117004983397192109098797524685272,162180745131974368052331511499049046493,1001911597385824040429772294869718268285407,212692057483959033993285395959386706400,2373971972710087527704672076399106611384802,220668398984603230484223859161219600869,196739374274607258476056057037340283366,20771574467875786934626448950465000,206045106109543777467506054760994902505,25962752021863400093072131648688619,15253996386682796349179506987930093,233962301564917944548541147580503953902,249914984595977343288003923809345999344,212692057335377215059369014069516308978,1350338140017779477581043882861119606657526,21695965194234462769657,19229546761166655046053559698625019,225985960004859882678661500509356691964,24015492156778941693797094019338749,618769176341856267385402653964327808570486021680389777930576859647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 446855686545135023881490808307667726867691064312230400702005083069904288359081771741127267368055900935057028679619893965170421386909084314941122784048312806394343152681606940591411878657758233928429611769613572961502132642885678536689620118789202301156753680598028927584129624414310163199760126331733421467659104873088064964253974433030690136056361312925026832705356285002363785253072384319357561423926801741511023192832651954859258697450510304215689201660227300641253102009430916954348422799928719205515071374657169812948661530540723212791259026464594085157955550890718295453901865356441842437736667986007318734984722184086573845147732791921246078745495936657689309362856486383461227481662131388543494726322181823043660400683179149592404876886820166923094018892767507363601064538601154004146284822575989288797149491146560100062048569129337602299205013553341470499835729422548208737012507317720835737819548594426996601050401958004312477081818402581647852694634080537378282845206661001168701251872105051240400980436070214677070968538833993592809596882551348297583697182226239199388391764613502931213987102159637051757666498643301761585042809038560192996148586053205685321424311675321656836225222805258725698246754004810798184626139158300466909507731452798861854998915434178594946551226459516498641329921411735878770369193006993423434371592015176724777421288608418786867839349406503077237432228720716719106792626227926347396436951080722779204397294261091070694559160432554133416122825275664612586021499467317781899827913646978524817490669152912245311461318019289304254933544235025613777448790646759062529314830139602874099259961105475979899212202953461274671775070287311909346883174017981860877125461928806257442681056856417551955965255470703416989799801059936768475499815930390341464371660284431671146208613415637072552177065484248687776562490737888538251478391389595112717726362847032406610247222316925094588108547775112165444750980808572424595888976484166962126046925482314617771161722763740107579091189257481877393669638075675424333324225720825217926925902098414069403518667716515830748046384762711195472968296558645675704138775884026319874838161336686848699129335462144794330361202733066099362589483268934318572167132201333994878952437453057931062720610497177023717866446415849270532714615326028362697176965265007085078495361130705696096769958630746634672094436495385567912267600005243685618039839831276846226186614575566438729430149996299284625160028469166489422277890812294106805300842996829701060551942473034391546098405547811049460476681319680904172665303393484246343536854611375810506577018968831310061143455762768519150574787057850824213834183209047601312469023015066046247690297219288865149836728084846905060053208440432628452601351989540821642283944000467937559258987267731542067153969992622911503992564900170947513739952351084236915485140925406882566074345389006059332669553099121200306524926812826101845610173110426085324406735212966225835423329173520035878455706281229611985010628241426896477779092983237459292924504996244904769176214916388983087252835562781267100722960932371923775508856809259409138586303661317869119102096688294231642742937801352028065368494)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [92450327201428104341735479749694762736957851996691,35537218124943994551041024373494294,244597423605431251003613933502228599319,196739374185455023761037313553412002329,24016036828635119678110564402598457,1889953984792138484240562639224075742132393882397885535119509400330504605385462531,24015571433298488652639064568369939,196735561181581219780415100482062914422,1889953984792138418420380346375834055933626580103865335810074774987310071441101741,212692057483930019773614647058216293294,11927294933280807607362081801409460,26936109646286007343011323707790261,43162096766047774152942870219264959,126832664931673686163943990333751884780817163053223785977053021540171764743430620879885253,1039013191120270827102158770064536304679463397177202157109484681627617285053478674883051361245,1039013191120270844292034746146357653754343801958084716818095634781480938501863483944867042288,126832664931673687157795464271593070144483609041832248541682394696080900068535960474850292,107014781143756877376231532551246975993,230706941926768654380221276116267499832782498538251694863446140575248455668734,180786691055414826934773596026428462079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7552602524965261999898267594514897177025566369433395762739991209358719206882325748252921665973591933793877037849697319948728216667523468732366170161447861081662289446772718867372099899930568554355582584066674447114098230364856249457476379157807576164936309838998708406532274857793604034263012350524559868878671119825786379785056171273452844520405708798286302067614949516300620333553648472689587250405612880628803481434244466416947718114831602051997226656943298427211913282373161321588209165704444853436157029705094895208970405191952509133704099022755161202333320321229267245284456083542148339492160386997231201546060853628654215997612644071938361982080077274609179276792076732065422519916208771102532647316093153699931104326640366263851946722034902336445131112719118227394980587192907573759294340782456630625088948668712758618659532596515413723078094679104020176747002627127733329982343576873891673147939535991006490309525236256105416984119933630239777779834899692643217911250583273578694347461577124136554064672775864183639531710320465650262666240394847823976422029923250442429746593388441142913520057150218897883485250604695920805679767328302174246440775442503854074513854533731066364933304597849012073590362955087415763271913746600540385849921476757493525537749110957686158525641832563976281752969003574580713438960107284113218160156454768583130223020386078175297268959882859171211617970282084612304116488411948678683387051431268969224035063476877714314929776368449817658259138180885610183666653685499683070173097025129789387801801081723790238503212493752025201599067645879933359519135940194236435907852393853014706863203064728900475005692898723911495755705963751158361092878698253028193151721726155298501208603535735989542389786032959044910469623750774566603495644748507842216917630871501850293287657660409194828292256812257706457162815527047682653136595356832120348547529784899368718345026689614541963636851957706247698303345732740153168483869204568443656379302657430276923655277206976854114784183237684760269975746872759497816049003316544008714448643725098749829682321038690414611833505467652303727313530494408255023746399648142833442789163243076518757563647680620932604071788890424054758205140538047712679503260251998590293544320666910100236334768587943428555423921862867759831645557278720944151822995484933785927429748561076068804252351608031404742818854137764902680984264539659644568252892190309242719941345177433378215316974822540874372200745596778628978468743599507421272446663118068353148456806413800356929629786985571597263257361643085931496168113451052634825962524793454566702893706328859920327321640658759329344394627436055863747123725100959260313866590728988151995290400564632687534821345117634333579408912165056139653525115366328008578644341267453705375707873782778958244906119970207038119128199668588599665014914143447308646022606837071506447808194778077048482682472235500)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24989711368122979023220606944547888,2341300877964058310528334680080217579885714,43242750948432238402841872903017621,1807715528375983369304425462182405211591833,66265298808847388579098,271179793743935201531046476141237638430,30830530399284353119650688324736287,252567355894381476621443718037472711969,3149471794041146863022618121506,904926602834769997330153660634494551728704382200379177772756450051011166720509555356046281166882106086691,909406092319125605751389976822783191584236251480935776720516654092710015010586882549783783986912531944740,30507200271690417996945696361289000,265862476172014914599720371986606069033,285803329829594543882776625237187826986,29856945013238511299349896722158892,25962722349988821341376621411570991,21073691125901256158772392438078777512477531205111614785393271304360681041780236626500004606391396327999969315830735743063345,244597423605431250413191978365706736948,2911758290802637286683556648245,2341300877963929563555027474510490168104246,25962752089563983969351706162402619,289791500535351403257753963260164871485,25962752089568706389893164498195775,314022468416411521416491157383900545545525826170195324924193666594337166731088837846466018832401938957865341570618689,271179956122054270383555546618413192514,4912455596463784758257670165828,25962682735907564155164629111149894,29856945013238511299404873109771591,297767761025218769955777781656116532554,297767761025218770251015761027040023885,2221506200552036980309000792616955120719182,180786691213871151963536491380830639439,2341300881777161219535163002771723456517456,140939269457,311059148824479106845913790120268010834,36348603640774365979220955191317844,25962752089563983807211123655054678,22068687848796335998934887491474776,2795589178279578608735842149644263346977369473755260228957,42594189297145527381072347183256927,24015016763624158979734246875469154,4575714140242945341170752361827,4912455596463820795857493038436,329669314529129430118844100839923422566,244597423605440923147914468705386665320,212692057454238801643915383324452230506,152295843309078862493206729299900217558289838226701418699231163404182961636664860834211829855916496235,329669314529127012267078770800868201836,44542568424457712653901311507502446,212692057454248473050364196373801211248,41945152189828673927506035142104433,220668399459952862018772237913366631795,1807715528375983369304425462184607456073077,220668399459952862018772237907192354167,24016036850396227171037260188620153,2733473160643470340087429076346,204715715923870748239973569215937516924,30830976061325863755319075577107839,30830976061325863755319076650915202,180789044280418483373714350468254406022,4912454387537965143628763895177,150108592584295850568834227072782596192936668795808206262805392797773008637465484910988316678893442444,30830530399284353119650679734310286,3941850149484205748954369037711,291121621541477460303176515840265360785,3704068939758483449699226031506,29856974723799453788243500499113363,2674044785497858175912212895124,24502874109260193320881697697502614,233962301564917944991317048545599985048,265862475864968302991017218532130723226,115659393668963412759967316995680059688624250259240110389099505746816248900075314120217984140780344734,1644360053834124834132871930343378427254175,220668398984582678007402633110841857442,220668398984575424452448907742681634211,22392612138036380899976930207602084,200734117808355358642840545602935657894,29856945022911245589494672979957159,249914984625692740376979467473628992936,24015571422417713554258430401975723,40242836263157024156072184019195310,26936099741556029352577140663915954,29775706427637671673137684370494899,249914984625692740376979467476850611636,25962752089563983933327306921514422,314022468416371198354552707433118601280964858673855317287367267748517638971491196734116439085748652841065246806349242,180786690887057403723516010550748517819,32453915510862602248077773164025277,42837340469862738669863241236420036,42999599746691952033254819246708165,5189572799381311270169442850247,5288608002524141692161372788168,42675318935560134062768136188401097,43486615319706200879726026239841738,152569249649676738983753292078289920228958984405563070253784384729984205761564782824614769003044378061,150381998924893727059380789851172298863605814974669857817358614123574252762365406901391255826021324238,149835186243697974078465532704810222165259294190100545148013991818343071276265553655704487089097774543,45434994447018386152554990564087248,138791065041,138791327186,138790016467,138790802900,138791589333,138791851478,138791982551,138792113624,138792244697,138792637914,138793162203,138793424348,41944676733798531495709248820712925,41944914447302065171209562179835358,139867362783,139863430624,139865527777,139865789922,139866052067,139866576356,42269195287456958222492404841289189,42269433000960491897992718200411622,145239021031,145240331752,145236399593,145236661738,145237972459,145238758892,147921341859512838644461724845664974827583499364914993826379622191363055638266108987764803501870388717,147921341859512838644639593256082303470575270938068984266141442537734362401966099722883913059202602478,146310075887,149014967221904344606647975959223785510260084080361600044592507494568032137865796949376560090381915632,44218049870799285927118155486926321,140937696754,140938352115,140939400692,140940318197,140940383734,42593713841115384949275560861865463,142010914296,142011307513,142013011450,142013142523,142013208060,142014453245,42918232394773811676058716882441726,5239090400952726481165407819263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 306367986602359008851173368833582599435933574491754513338635918989221909475576649523919469381456143089051601489997594568452847709781291395980979129722070820658679318091845453687111583340018123895285042356333107393071426603897044289369977269041223343537273735972809251512809357239566038240134450922382590124635282331450999051224796909875255399677511807669314829054037066072955302310071304575801076680215828811968412128782882583347020619904194837556078252245420882667724270825071038563386908200735987793485575510342636372093914711587255916388450918227069294344883884193041514899616341845163513067850852386936036247232985862052511339187720381788150274759367908644748488656393028182528036331553222715300953117484643670644232018815721385891187920776887564199614478412558299725943256682200297771089269840380898203251263190488890974713209965989996139050707396377080250758963257978940033920692382777425997502494628731215749299002706259258507772149989222553604390249730324694679278333678849461284739137889431231437444715062584117806628117117235253538980945304493065673854871546015262060118151332812931380968559558000248360503235846822872714974180660295918058684136493306846961684329406816044209637196532162342265715527341198319885524477973020219785435870786820505118490157703653532580019528625171389050216705504970623015357941708083098528550271404342878483343510145199463357959424165578897484561004461069409752276036268826252330210074631168147714046029070037634068990464199150328762954288858953886272421102533377885321974304710549660444997682969313420352694120188500132412452634953399599089319476880711076353020469985441112720032534603557655235132205525194646923068728494208704670233625887762839876137415512048588734021904480517582681144261575848030558210558097295073434266227828616744395137610021926108832751621751356223167353282329200879761111047708324852706608983859279795436560927169428992638768013454661903751086409799734096052601977662954537878250012850021219110123090480504383428781172242161675948015083205175661211307343678491596627431431538151522668060305812002673337690382176266013049891177193314618988412743664343984901419837219548169622776364730908175955958956047413478811308236116499041556719168725165606245535898400977567735690041139612410131556849586431703938320165059403517263688469897524914850176560430741775915405081432823387034798824554214191725541557586315720156038904475316773473528494611444731743357243838500962418382156998593666903800448713751250043571041412545952085201916755692085206435594783359741699389150766131516028230423625084438628081658903573828868214347777479779518987638555024155873105442672279682371397124611535262321382192799521260914759286295238230282666251314242397175355567816241648264619324305704280381176070713000717641629311877801430476688626516164903165449359885086888880158731703306273377226455014368063826386841859424629884512978110553103723339499960450560681513849242962271256692331011856766054252060309160885989400372283473038622666022609345397022537255244674631163378503971089075049122537526546322966780798749486436576173944245268040641539776735380723145469852855726046262524656738065798946115174311891597814165906766639353722562519711422741217417617459631167086625855175339842282495683950065876781875856719619221311107195786718893763643098008529357803141929973730675164416725277124703950318159741669101910655487098361196713088162629332521216354883321071504522510557030152081824558129515845115314378781179986518298074432)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42918707850803954107855503203833344,143087670785,143086884354,143085049347,143085180421,143085573639,143086753288,143087015433,143087277578,43242988661935772078342186262140427,144159970828,144158791181,144159577615,144160364049,5318318563466990818758951769618,147384473107,147385390612,147386045973,147386570262,147387487767,147384342042,147385521691,147387094556,148457952797,148461098526,148459787807,148460049953,151202217946687356531020478186341406875613253511254812481018278100977985137065172872600073267404969506,149531956771,149531694628,150607009318,150605698599,150605436456,150606419497,153389468671470368455392980413459028240966422942148024917444048707387938136264548795823586444428023340,41864200768830801872999792976762413,42269848960903835281478738002482734,42918886068220688735045050043635247,43243404621879115461828206064211504,43567923175537542188611362084787761,43243642335384419916664407853504050,42513000181990477314493308056507955,8762595218031459531729805416699444,8762595218031459531729811590747701,42269611266746657269405941041075766,43567685481380364176538565123380791,42270799756893072633023721590887992,42595318310551499359806877611464249,42595338120010274713030112283137594,152872903351945423021205300577623873083,44217594224227918884573400583509564,44542112777886345611356556604085821,44866631331544772338139712624662078,45191149885203199064922868645238335,45515668438861625791706024665814592,43893095480028267547037878207059521,44542132587345121000604190248212034,45515688248320401180953658309940803,25963197756440607443559670334101060,40242836246231619887554211526121029,110464673197603759439716023026671698209070359155319723849213433844117574062562201581548618305966806598,111011485878799512420823971780124901316435089292106418056703693126551515504222031561252903317640681031,26936753373896771997326899487872584,30830976061325863755319075576125001,2931508511770125558515583161930,2931578632419250345192301827659,3644646608061341711345616721484,2931520601028285667213412931149,3644646609242095408873055229518,26936753373896771997326893313594959,32291636424574613711617968346076752,3169281252668908119266956416593,3169281252668872081673844430418,2733434475017242671953838478932,4437086614293784211702045218389,4437010451524426632295009490518,4437086614293820249297304688215,30830500683885788332523516058834520,4952064843050818288247934424665,3763492480381300689683561191002,3644650234838872628229737813595,3624840776211147409582806472284,3624840776211147409576364021341,3624840776211147409582807520862,2674044787859293618926168249951,4516285764802221305012859180640,4516285765982939033117443495521,4516285765982939033116906624610,4912455596463784758257938601571,3307908780684068547398021355108,3307889435804919377075756275301,3307908778618033211142551574118,3307908780684086572792720856679,4674761435005335321266385852008,3466384448673483194015612343913,2852291226636452418628463629931,4357848780225334956892926252652,2931567749578026538715247285869,2931509719957967308410813945454,3248480404358026903089242707567,3248480404358026903088705836656,5051104882929962842485103203953,4516285765982939033117445461619,4575714142308998702820923479668,4516266421989107470946063881845,3288099321908733349558586054263,3288099321908679299764377228920,4575714142308998702820921644665,4575714142308998702819847902842,4912455596463820795851050587771,4912437462133768681051288770172,4833217761362263787724288038525,4595504256057592763350442841726,2733473164185245202239662986879,4437086614293820240499064182400,4437086614293820249297305212545,4437086614293820249295157204610,3169281252668908119269104424579,3644650234838908665829293299332,3644650234838908665829292250757,3307908780684086572791647114886,3307908780684086572792722691719,3149471793893482829642153793160,2674006099871630507778622297737,2931567749578026538715785074315,2931567748397308810611199841933,3248480404358026903089244673678,3248480403177309174984658392720,3248480404357900795702069696145,4476666848432160529054062220946,28559851264043388645279596993844884,24014927634359034497631122274653845,25962603507745050016945417319618198,220665883688486002845391156710414390935,24015492156778941549673108507727512,24015571433298488742719854550980249,24015571433298488598595869039924890,3169272794910591342927906903708,29856974733472188871030606461703837,36348603640773775629365205426771614,36348603640773628055414814773614239,4437085405367964597072870512288,25962722379003041012127721604519585,25962722369331634563314672255538850,40242836246231324739633639013783203,220668399459958907385740074008964404900,2931530272877618485211369182885,24015403004544226530929624579446438,26936277996459205673996728802875047,26936278003712760627722096963098280,36997502145959059064354061806737065,30507200268063640538086415674381994,28559851265248772581947881634043563,38332820851607812299139734794081860507930280599835853357537509694182178462993613308056780353566387176271534724780,4549711394572603867728902718383357571207632558,35374939035030261663501614721930928,3211666669366701461346791100682493295813826226,1484762177390098038750675224282599693199971829325141683,22392701337419202919728546404505268,354244615838900883189965544579389298358,5620457541502900817219817707998975871757129400,2896563935180329289225474785376220488996537,26368023871697582285618073192175290,2452289220652928045791645445810241340337485679537575532220,265862394982955378107340423002442962621,249914984625692740376979467482219419327,4679299420362482113227946153895609773033196701969452627609292053284165738682606377166025641996971485610219203,24015403025096113002293316307949254,36347989618887365047954577283880648,1481023850745019859579198114395175669470924,36347989610424589072672802137446094,26936753373896771997313699174061776,30830976061325863755319075576911570,252563705030931376126233574522846287572,7239232804119049745371730425634590856876680098575943128531986326591197,354247131342993247830427383323773179615,249914984625687902164817707546600707809,36997412993724048735567014506141412,36997244631460116396829827500611301,2232718262727528424235165508932022979979734090211921854607572082889944068343569364130033932007,2814898823222011153470953464510555282020072,30830530399283615249872336041449194,372203474579307724337596985681841821420,3288214172222996153545508919021,3479275619725248328983523385117586881175983855,244591987919657472651178308204752180976,212690516020761455292052988652118087410,249914984625687902164655582358061946611,1341079759840499971006083916684386130050996685400184564,2874788520043643710325391624171279861749493,249914984625692740377231704237939529462,25962752094399687247816819930994425,25962752094399687247816819124770554,25962752094407951443202838046873339,329669314667782341296265610299314706172,329669314667782341296247582706665690877,3961659608259324773984574412542,1229689590450551607860315102634928996891174804879337052633577206215623730744192786688835228001583837058815,26936109645077966967116631443379968,314022468416384642565540252222791804387270308673902835705241106987378830473178150180679118905066148541225012874548994,36348613619248818930129712503494405,2880193821469335973430541766318724724397830,904041075565377921909525143115272847847696676619228935,25962752094399687139712835882325768,1382966395963663943751220280835359675565651526741923594,3644650234838800511252675729165,26773880095735248403402004212553486,30830530399283615249887734573471503,233962301564917945138891016528707688208,233962301564917945138872997732151695121,1227449845708373803651093341568545335607351701614474396814137830680187804075692278978328484602592154982163,3644650234838314113696827479829,200727544564406592507241439458740344600,28559851265248772599960081387231002,3288206923538307164594506209051,26286993318060046824709804441835294,34888101768912445249923409650325280,265862475865002155865607695309296113441,265862475865002153651944363268621473571,4516285765982812925714162161446,204715715923870747649659740058528388903,174443973988401363246565036099699655027577094983116954663274223401,4516285765982921018718397142827,3288099320875715681430851163948,43486476661956663344217073532376877,233962301564917945138945061923259389742,233962301564917944991317059540984764207,233962301564951795799709984695933474608,233962301564937288689946671139265156913,24014927625896553688260121381279541,265862476172013705378482625205320030006,751327671079381300143742187551609514912241527158019895,180786690887019922300633359198328100665,36997412994933269703086823031707450,36348613619248819020208301852235579,36348613619248819020188510105638716,3666789717468756055520180534594975302442822852179804280407148453795649,2931567749430452586125570873155,285803329839493228493781202322612229957,21073691125901256158772392438078777507007400659782152699767177270327376806339210322255731468871984810851222867084765258946375,5268825141297717893649918793544,24015571422418008684149211246237513,249914984625692740376979487273428686667,10073617124970918771594685260203797062385436295061414421015453080694532718584728579129442500410619381822887756,29856905399157254167244872430819149,36997412993724048735567014504175439,233962301564946960096377471987784619856,45191318289781158529746954191279954,26449272401930183902095359579625302,30830530399284353209722672281720663,10544766676478624438165159962418319496776630366195948197720,25962752021863252519134941309998938,2931567749430542671314674816860,36348613619248819020208303999817565,107672989922924603427946649144337168615704443799778809363175264,218001099495982104173155836724024448865,329669314529129430118501833881687594850,2931567750906282192812317611875,265862475864986437616253205729169938277,180786690857339584945564070951157765990,22068687851214777970012093631698791,3248480403915305045320213469033,1742442458415276322546730454003616658528110,233962301564917945138872986736766785391,348928272010818129802198241841128773489,233962301564917945138945061925136897906,40242836263157024156074383580239731,249914984625692740376979465283196163957,30830530399283615249898732911466358,30830530399283615051696364278159223,181245383063859461951829717348181540571412602197883,862311080207371770828475226045567417779263266879826537581291837310,204715715527663444600999124053932513151,26449272401930183902095358774318976,1595459959802725429652189596414422045134519129371416450,3248480404358008888690196354948,4437086614293658086717048526729,196739779833637423912041247776539154314,397739251164516792961963917,245260739499398512666779906751748642704,446096283949101959950210963,1030085803425866628615685379990,52093929536524157818778,147926214596236314458196296519638656057174088944394529223174353587935015885596341816090681746540042139,138253991962742876746046859520825104285,150108592584295850568834227072782596192938074964691613271479647395420422625049494328328457191614945183,353588683574009687255113186076496533411,233962301257902770029004739477327878053,234617179610039283159018800368784086954,34888101768912445249870633092192171,354245183993966258135752028319805183917,289791500535351403848500148974770362287,2814898825899734948486219871193763530479536,29856974723800044570495402229897137,218001829662727834747198721987784578994,236968727547448260767086522290024252662352056466834517009813837751,28559851264039846780347651235780537,151202217946687356531020478186341406875614659680138219489692532698625399124649182289940213780126472123,289791500574969112473386983034631886783,446104400660633770826766272,289791500535351403996074101564446775234,2024940593141410843438103237684742134126866158854423708009814045531619249837332347964694304709,36348603640774365979214356245157831,3307889435804919377075757357001,285803329829580036330057194135986018251,36997502145959058812132676432304076,121319087369427989526499044688662689905019254314958,20716317873896542494932717044349357459086577534395991580690056270894793665706338545928249527973396789293184525677213400200138839390525393,37484418636611283793597867063973842,271179793743946081863423007803809994707,25962752096817538851017280993007573,200727545634048443732645679314963470295,36348613619255902660002401454823384,36348613544293647100473241506715609,38332820851612734414404179848871620011386395854417144988797519830588788443230874493900993070602672566247230642139,249914984625692740377231666862328911837,24015403000916416018380011912566750,29856945013238510993142506262534111,24015571384941013092152927922165729,249914984625692740376979467473628469219,29856974738307892383735678217132004,329669314667782341296247521126498342886,2901971893925831704530549098773975979366375,1644360053833817841928238240636792017688552,24016086405474498940258565040117738,24015403015424706445376282910922731,29856974738307892383735682780534765,350223293471761720132748217600978828229702639801178096,45367538330292077015952268126719685089551236019009739463572927459700006938090882408981830046962467923914422337359950431492082,271180037271499730046202059479529035763,41965017434389698994899431035885241410077246356048445281603365106438445046,291121621264178891503251327662302107640,30830530399283615249872344632399865,181245382982185712364823453995543567656016969897981,30507200263227494501776518104750079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 518110339960788146849787442169026475009162903081407138282294749930664185947830241633375896503727846121900573794474722041934661246143111330719472457655531688550430532334491532559808959357895053129411634474982800982549927521906655033974116302986402642773048049893470831539349164179827010492103483687789119486488606919166298158026569972849869753850145742934110878184747294021917104673200845107276502532704895060453178987946550355839274388247711929565607457410318250179089772270023879726327810179726237559705140671092752016514624383301451764743869966712265227533489806647452130410528478553559133181951181853520488967919873293113582397025023639876983740276567316706884063352107645019056837067487942113490397251855789243361501407711985558478453816517981632666010147840010315869896715806209426729093084598203432673933122626662336058537081541136390146362466654538844963425454284654748832679413229103782511274101521877369016205688251072494925045062644138419696328890969604556555917804082099206581588475973986426063558537757507356391952205401787110890774083125715268877358422538391435116365439968086852841328566516188645575825906520399085071291577227951118673595880808496454808462655126796460636344729882513376242612397670570651091365342406111686818734726824048586956066985676300559104636858661109883593772643404674873543136523666289871277751692394232656777945637103373595206547590468849940124355193051826012854597142161278712715986293204518630560018323529325606495518868240981565505346729439200315366195612663318497351662450610635794942681711384538170420537694053716336232377672295029341122094676443460648910595809052998008512553430787470313179922157044833649106319817076541932186875986624054736516169019549058806259566894864467013004952358188170354455198437684598475584352022719442937179547413407891250908889015401818566361767122722261269700793878743590631962899508824530159728874624267844383089220192944177160810747691354986488184383532316860754360257536568919661394881578772169137391910364376837843134863560982286665012049441236378711891687044391118822882310426917857853558107845239957160467307504996551696090688684511635628322137456330220682972686432743435501643802670785508368935054810613065606861440146504205768641199243321728163933635295322209772207745471519584112370946174786905556018972075221959932471471089484061197147874864635277732084090012983921625205447131480470416412886688407233455202106396542678563419719797394409985302451116073312021902291699816003709676932745103322083651459924815068718976880146989140229368165215341117406127447797059098132666562273507478469858228130242698184872204689153943941245292232060559433952186108577296348707528224548955782789595898659275002099052299312397380900492220533717200354977532879747932852550212406454756092166143872341148339810433689073098518321093828803028072597959411321889262928625402845497116204472084023318044047995017634296122424511917438418349156600927574377272526341486005856257646720941074318108413968104784338059093837416935802225188745956486730576917458149328331156306770294900419959698724850572029122664826429205859656894427567060059223309835039931310749841264246235851390305143443905033943232427935984748284857494565099282334088634849979865557789281373517426102781094884119806727989100097442112081867300580865937124921942022855452208081649929079849443782783367516766971346313653408909805132467818835738112206347164201624340490691994315226164085356041922283409908377571994057532178213321702129218958777024611647677264892377352923262639652166265787627193203572705106927297162641750448167050961130441607509443714768275199952420625940024397056365808107980443635052603833844222508268348711383232172757184278346619033929703011511256400520782108003898948516698743293653597327687214425869967907259976827686774165881819534180600514790413339749851325972821949568731954423235645251093585695503910600869178682943988598138053626815778081040388471301645627386207745312581097158730809818583988694266386668372054509044120198566717920977263653061808567246184372151898148291470180913468919643830731864817238699551429071444376129491342961382202684534130515327885682196140283540683226305770612552429056173388146843614083494270707811476147528183444326434813780532979807585007417127289671912335710274666545375077242439667307251791538585641801328073334156081692542096922406)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37484418605178179447921781963692034,3763488853013491957046961412099,24015571422416532836517127920326664,11240925983341441521007394059237973753093756938,353584464743682867896637870471059150859,289791500624483086086589599843102627863,353584951580955029456525739244800514073,24014927625896258540359344638302235,29856974738307892383735677411694620,4437085412451604391172205090845,40242836263157024156127160138373151,24015095995414188626730668753360928,4152127990820226573958276153550868164364326363594021326639509989857314,252563705030939839788697532302248220707,40242836263157024156133766066608164,289786957275600183955413381805773592614,3288119872614595078127415236651,350936555684355638941192705867319154733,24989711416483701102559725712349231,26936099727048771907200412662765617,354245183993957794326849152608494524469,180789044280397931634582743388680099895,24014897915335315691232747059419194,2047303554053635309039967933707229289093179,25962742176372263093370273354127421,22124680539817591831485038769703506774580435006,25962752079892577412450068075026495,30507200263227199299773161467582530,348267877318712142683245419468543039559,212690516010925636152086164764332398664,29856974733472189069193388112517193,351586159847331051444157930458828609610,212690515951494842859830994535776786507,4679299420362482113227946153895609773033196701969452627609292053284165738682606377166025641996971485610219596,36997502145959058920225662143010895,233962301564917944991317048532981880919,220660610242190476886619678899851106396,24015403004542750683273349849847901,214361797395661459966839499194258759419978215345077982680378281175672907298073721614473314,1756051844265258680048349177399369966830872039487778812984203610661748300892113135301342369895,4516285765982921018702288820328,196739779833645886687998519554443843691,2931567749135250637747737106540,36348613619248819020206098801793134,271180037271510610378578591138880166000,30507200268063640538101809642477682,204715715834672573900997489475398572147,36347989616469513300632327317919862,29857420400348812579478538015905911,22068687851210498055109441380161657,1484768754816580946555054341132087982547092554900740219,22124680549787531966617639276617321827729315964,36348603698803543262561294213355646,2931588303825807262225699215487,4912455596463820795849171540097,19983809010063978008470333803460376989959362697,2047303554053674929168215959717538937739402,2700778631646068291820592621434194481289355,2700778631646068291820592459300206359779472,36348613544294975410161736666749074,36348613619248819020206103096760467,4437086614293820249295156975765,289791500822568000662839593871653607574,289788985605692233279457030375621662871,4679299420362281774797330907480695862784458081034650068058778038840597956908400062018649945503709372103104664,29856945022911246021895213595138201,196739780002075849433127916062397175964,2901971893439053865579837921443282954590366,271179956122074826697839982942993782944,249914984625687904231195361362805299361,24014927624687332720740317417150627,24015571418791378817263514471897252,5457334272644266204504120736750811895316614151045778050691808496224177820453834076483881371860166901612384881115696044198,3169277634155644630609611987111,3169272790188170816862733473961,25962603507745050016945417319389358,196734181581587359190634474882099353775,2896650335486922270927977336381814061734064,271180036964461581656322212317681588401,3644646608061341673967591004338,25962722379007763540757770020624564,41378651200962255659681165497800885,1595459957349382108992000183049648198050710214917855414,265862394982954168886372903193915431099,25962722349988821341376621411342524,3169277630613869768457377847486,265865153450081387399248813215248292033,34888101777375073651259213396515010,265862475835275876673440246468148992196,33103002145452433817909320525551814,271180036974392908297564157524103141575,271180036954558061341822885191557486794,33103021987555305858152680596969676,271179956003212031039557772898600753357,249914984556357215335738345605862004944,28559851227771334232054041977854161,354244615838900884223001227105633671378,3248607357655079649977697573081,3383679019506195164679838232448158383390542095068301686511282872752349,1484762178059212957491922394822854707339775886719621343,28559851265248772599962280142051553,249914984625695158228618696741105703138,249914984595977343288292189362085075177,297767842768886324823232579614715320554,180786691055414826935007816193742739692,218001829662727834746766376423557011694,42269383506330724898931301593290991,10147103151055498112313071905519526214838355630237508420718738455598095405490480424548235612737106172474136824,271180037271470711399096540311254210811,2253109510309658361462818949658714831159504741454826434109066175605359138127968153541684599048,359057019408000589192337675,26936109651121710621469832621758734,83125069013446640536068684552328471924876842966726023536105572927104286239046072158729849803582609787645690222874,22068687892318255800852101250423067,1238648569419262824702119757302508805125035292702318589566994836848057123164615238639890370921185929173276,54455112777958980426013,247185130998707378349094727571949204600789290460410448982931414792052489120263177953712414,27422946905149826026989546490665247,21905774882800077508576728058009889,203386325559850936588259100740848556322,23853123972658047252902510973786403,21905457970150020451226353882208548,26936753379942138965160792841165095,2931588309728765365812755437864,3644641772357937108058887199017,3169277632975053047279622986026,3169277634155644652601455581488,24016086405474351366305971874011441,3169281252668745956693143198002,3644646608061449813135206029619,30507200268063640285865039963527476,5199488416333533050810229987637,5239044458524485725745940961590,5110298694438806177156432042295,5437272044353652465894066198840,5278687557543279717963870378297,5397655544949697129464526444858,5556111869978225804651614345531,5516497788721093635854842370364,5159874335076400882013458012477,5199490834480320189646515673406,5358043881839388128300522248511,5556114288125048972284382124352,5437269626206829298261298420033,5476883707463961467058070395202,5159816296010221388152397011267,5318272621038750063339484911940,22068687852418981315028874801879367,24502874092334789106400322591856968,28559851265248772599960081120139593,2931588308253061875310080956746,25962752094399687139728229582412107,30507200268063640285884827950684492,24015571384941455814010702051973453,24015571384942783979584009139951950,4575714142308980675212971579727,197398795728060430382278419822793562448,197398795817201784617382716648928155985,11683836680097637267488645384247634,180786690887050145741343654714395564371,22068687872975737888951016173574484,163706025371154781616953599482190788302644208736598,110356576607101797108096330946540970069349691234647,690804753951392321502632811085806663057298549687814714859920386650198049148038148350941049924962249117373286475471192,1287202963437332084736957993318950218541094544068843865,447606166683197760683615782468577704922341420401486074406953392477,48552154674371923908958,43829788191502278695263,55635704398676391729504,330041766593454182076881249,26773830569670458164952863059581282,8762595218031459423623622881810787,8762981469831269181649889574099300,42512980422099431470921939364714853,42918628614172464879400884390435174,43567665721489318332967196431587687,1113222863857305788911753062867354738832206131292073714434592950336232737663425882336882218039265336596841,105262583033126436868710354741890553928132723007791325388052842,1604372926958157698836743419768482128931013011853154667,107872386159347065404812297706829627713147262336835170689194348,41965017434389698994899431035885241410077246356043609283158967218520299885,233962301555014424824607952326395205998,44542112798441774127815972010236272,21905774932368840270103697900542321,24989711405600417246976269611571573,26773880087272767395863820668868982,24015571433298341060680873818593655,388070205934956382462777722,33103021952493062383989320865028476,26611551472500956498200064340236669,29856905399157844589200000361732480,249914984625687903788257317617523235202,249914984595977341221968587545823058308,2901971893439123215611988925883110001842565,43242770778445114142980012639426950,9926833213547554194845126853098000070577265325833971806229858475245379081537800963847757781156960686823283079,24015571384942783979584009139689864,99063208330,180786690887057399443330880924664699275,30507200271690417996972081419131277,271180036964489386950173348816080345486,25962752089563983933311912147687823,212690515951490011878973037893922068882,25962722379007763540733579691071891,2703710616775713404783830342037,36997412993723163165631924591139222,44708025664206230931059237916213664425866912771995740530940925722838334999805662764243922939022809175437526406245634004851097,2814896167119304057994264879592596118247834,233962301564946960096413498585780328861,271179956122054274810954279288916679076,8632008733587092212050453876761567855357789432715849144742,2177945404801116451703865372547618703940007,4714380351965818014954951186856,4595504256057592754539315239337,36672854840491326939714692990802346,26936753379942138965162995085646251,233962301564951799341646958827802237359,520872246318556035876081059660764140187873598341945787,102285482428,102286268861,12176773166748799625150492976980727700895406528,180786691213895330036846605238414875074,9048371541767018642498961886928035963296181382348410034633,1481004571746467187767210688394810408147402,13202983128245516506623520665225158532456880588,25962752089563983915312908680468941,41378651200961074887916458428045774,4437010450491282843585693620687,1481004571746467196229691425695015607835088,3288119873500074831258585700818,271177440806128793928224904897704499667,30830500683885788332490530710002132,26936278024267008336379222115621333,4516285765540217175348414257623,1211771632513129174175430524052576241361336431620572283705728078597827222493659846259932805232524460661208,30830530399284353119661683441015257,30830500683885788332508126117272027,36348603640773775629360802011060700,30830500683885788332508122896046557,24015403004543193477223899436587487,36348603698803543262541502466759136,26611551472500808888218677644794337,364890367446768142612498218911770253796,233962301564937288689856594747060558309,3169272794910591327533938547175,307072357471119636837153726988833495528,249914984625687904230979148989682457065,116933333969616434252208668891460359412122296523242,271179956122074826550266030353585805803,23853123972658047252902511779092972,271179956122054274811332581657615800813,960911027232220818239393647272359377425656651473590769,329668097554835392978500526735466338802,2341268975356205881830385299460412090522099,30830530399284353119635293014465012,343610791872621556206735088097146542582,40242687687381390649757184340433400,25800473008111698387069222691641849,12176773166748799644962375064497673980281461244,9991414494102617751018983689755499596302260735]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 84707714600786723584212624907175663775710847442778278746164377529240069013746526918406076040325140661857484699092223799767693768896518717675807556438243979387388772486166579637457051755109824194125204593734977684860825293758180497171840567522702444558605393688379274929175737476924089856146142273648133137213000317526963933958291577231616403223636386691857776223340752358417324134045512243715498343231218009759775326556340768774265910050227765101704577487600154471234863581429114412400570312201768268689207506506033497609021058155387963609354458077202071782936208497030952487773756575735872271964640854660699019798585016496989332158392117132063660629775290811346541286402916333988130290420671421605615312169467885313768039436062345316662800467776470679631322020833584514263181173725921093192093641885827650055971278416646044091362552088845038879413126642989781778319612148380448054760039296126740238098286852019633664815464652714789764528603156360425874986727999054290163222612658836439647371576947372096802947437917378596458414920879969550151011766807817198407786285576655062993964786483886004038307648020411834371173033687630836658252515392874951948730592292974077333050554655892290907132613306853210107916622299186839460423042760511693619800860616938585110871108614443024293196663139187193043770156734612495602884920491463965511277235620263014854278393724376362683324393726810080190040102409970485551151204890721865555499666553908722280846222987399835215728299252040126225138838517494408978846331702090780616907896181269520581593196260494984761085607505918106016358945812788095867152646205343080345517754847572196570807605512541897478080206127993287702095103954400339704810043935243633567569486925430681452533525587258779028959779489341000457813377861784206795090184827108856757898950443840212657652656019037022858858214847675361247821224004125510268786349871199005410211361138175728731113031599209083481474018422288005783308728796938183442280463210517676164866928046404791902251206778514494866057984425524035961932143454816242814983865107435057310582686653495070042011708854877651673080294210309439967083658194315439527195710794653653575966688532156771937847611807856458236133633500850592973417138302958158700220905952783538266461916477663602539176445792207114618936840342229805982473899042834395537639026300927679030054318311421318822729363437542963301885595807635269443897453789453293816619218068096169976203846212149556087833131576360511574276092727328144564248136917542388570178192907013632656554942905292912463887114206765169558693458963738860644363347319678923702721391366202379206495954393302733137208606109397182857940513718482236943338346997750134261686778672556922501242094044811196352026901458525265446530506546034407335767930912793809345173525630985241644807500409918428984324941127343970354834817194159259375496660950580386585186820549854330699094417283471797780794460415061580222939734090855104650472668176864819293800232639332088058708190687460836497593507658174967041144780128181532920674618438259679344093384239150922170789526097333709102498971475233031751903378523191345988142513873214965848062007220777550410843444779207570326453730798929562501425698708610980304972131262385383582909600582520226919393283500329170761079651599494627706119660694286049713056666074261972298283609580002021385859649029682026989408555360283421336349400965905967561999964076495959796669305392416240015922100098673836370669832410877291935409365677029231521701872365091334094888545343729685253329004169023267659507173668478341369326496746319272534533696811297303986887707552720766409534779040070173550033291760922405828722161423702165884757853727938517337452865998244809184348059561996964871638456900590457585547378788385137336398058559221254528227179038403112489008689208888429387543171932487217660515757499792029590315346504061919584690559445250627067763158830158152555936498777308449484537294073993621653936227799896198490370408481369523480718894045028078518324077985817666327747169851082807068631042543051552888496740842)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723800044570458016686971392,102282861058,40242826342711010006213884897696259,329669233399483758415451884721966324229,29856905399157844462984860512328198,1595404420867097256681728889255074673556724579534215690,29856905399157844463046434238011918,271180037251692689122488069902330763794,40242836263157024156133772509059603,28396621437383835144348461549066773,26611551483382469574447648922147350,40242836263157024138059985339193879,2911754666534079767403112274458,446104105891033157854140955,99063470620,10142324025361441522929803233073695,19180029382980763326010922409612572752151484960,1644360053834124854685791491456983064058405,1921986594551649649267268345641602916653608,24015403003334267657609265698478633,1617090934604280949211939098245918508554802,34753566459996380427636555832741417969961038425321494710164026,26611551472500808888218682208197181,4922357907851473458932661787199,30912175009865967195066704977336897,2204199759058845619027407269294291685725013532700598747098666116598982730146882650243466369603,19447578403764350494485233679613207966105737797,2373964665282911193225364101751031268514377,446097317110909466358946385,4575714140242945341170748201554,249914984625692740376979460881928395351,2373971310124390039708249346692825772104280,5498034083021036385471901430973126888002864861516658658621667715962355248945352871845882191222208772989842177332275681892,40567315194272303165123300609858149,40288013329350044785254,13069553010992042246355860416995210182237063697913593567850,249914984625692740376979460877364009579,3733735970368301969457898134128,150108592584295850568886120927115356065817236752104702882956835901203283886069669909447109217498536562,249914984625695158228618694529733401206,35421351767334236494457,297767842768886324675622598228019944062,30507200271690417744706725779118719,180786690887019920234345788377034660482,271180037053621070811828468729099590276,40242826342711010456573848172534405,350923493178663382704348382329758358152,204715715834702797636837746145348459147,47371563053654512605851,3773350051625434138254670109341,350926332983410195683655685715863607967,26044713632156326664020482336889506,29938936276057447385418354583804580,2941454345225658593522458630822,10005052861550576072360632763586792032583479489544934529704,117293223019939310667490138593108784160215018871465,29937381323014864230424498669722283,29856945022911246148011396324301484,271179956003210821818590253090073221822,33103031854804450847416890883316415,2248360270018290800717692246722,348932491296809660466281005539713424068,343615416796830301749632404772587117253,140914881526516225318308131789267147463,4437085405367838472087873821384,249914984625692740377177623666800466633,33103031852386599208192030580415179,124955209249291213438550451460929950491375220340536263243909030824058549146672661793917915143128324812,329669314667782341296679943664056048335,2009110840776696811857920514226550019824340,7716754817406511865505304920685925201629780695,3773497558581160744200061098713,223313615651037619525636379660901534541786426059430241594306632759749778244299322374068957,1829385139413300179156884591305185075719865150447001278071591140509875367370544097449876757214,4679299420362281774797330907480695862784458081036257226782394913804135522602713134265694589595925759377119967,13167719555614527817531649824205329782929833043260092816096,28640545140307069604022170619484900,330042799611146500409760486,170161873429871681712716761385766886120,353584464723875827563219733036420635370,180786690877116401986188172019386981100,42270255077785405874425325301439213,3179084428597937832759425866478,73524821064174516113362475346274931413321849449878716512934641,225985959915726991514644381635134495474,37484418636611283793597867869281011,14117795170470465304391943615159028,30830500683886526202271074499336949,3733681566197788195914233518845,312388539099347892855931011526531160832,28559851261625537006045940329487105,4922357907851473454532463893250,20690395307020363406096616950209283,30507200271690417996972085445171972,2703893177414832305747809311499,37970810195956005809851721063209743,25111423198109535113332885581654124277511383157483258131880722,17363644247759757676430328708733716,3496174803148203820012922739482,35421459800942292015900,7552964202039888681551870985883288603421395771230087879455,460617562613519507898080034,3268295909090913988742438034211,8438462922218652144573797151906597,446099678294150901181553447,3763488853013203693685460867880,3169277632975053034082530237225,3169281252668854067275066940202,2052698227172434172356616876867954600418091,28559851261625537006028333647436590,29856974723800044444341828588968751,30830530399284352705286530546441008,2069001871613459173593639282677774916885297,28559851261625537006028346532830002,24015571384941308276095706829724467,30507200268063640447992424303991605,25962752089563983933305315077921590,25962722379003040994113323095038775,1486422505706640579242003248976725815696184,691536856313148263529648024295028159683387,84326752191332070495926856821997883673986639366188319684999820498233687664597220108840092505711077997966855871293,4549891071638355204385110300131858758770989887,12848960464113831284714535611809212740503681601742701697856,63583037880682445071679369822354803458437265529665,1053712003611705592291315170503120633263531596153527106,107066489577462889866352630024235140246282740528980237018569539,413046755310814839438456815484394333870361783832884797891529513796,1311161359242983126051279864466926465550610328681323333,2528847396715886535025966436077802424204904484179198191002201815495648370163028618158630396228880886920692070242722190177266779134791,1414231471746114276988218891081657101304420397279888438852290545266190775475000681645311932219625019663706320664651537441224428460872,203420686194646153839421089735028700937768180027536332896688073684023398363797987352746825,2060145019929749903983484869450,16588313339014437629457606703972273159485103728509449581345309473784989352069296759811165823015755,148883677931155638797698606565929524044,181448059778641439907432735099429428045,16458891953820091007365321505732923084446473038,234620424716309014562779574406723246927,2009142084206554078047524597867788462299984,134831242885694185532614019599237824513960719784785,14604483842678171126063670352780117,8921299992337240414333398960455116248431991642,8028758316631221398439829035508165547103722355,348930787247542048227791371861170953076,40242806535669791162333527121763189,426761587546799704031468407,41378651200960041708103350944766841,29937599234316129165530361137044346,27016823265510902063684071874206588,36663613475681846271812945831373013539505639246025000904132392460279192449,21294430418506025786934206514259845263562551551954648928951171,103139257069792194101194563752328912535715378695629385080671377479223283620740,20690098154257662375062526068661126,249914984625687902164655582360477866887,81849667535685986160247000994390117360796541492107,5149982904610735908258527517580,2874788522477691342063081152862347763981198,26936109643867417779956117622102928,1829385139413300179154013222182107580628733883318153948955440021957229814032032769890821708689,140913745681813451726148126357649234835,680645160573946205408298928809460843682708,14317769954312973076377648522259798264689826710,8762912169371864912962428359252888,1747759363501921314341154154637757568359322,11061866597186511232567729575578131291539872667,36429317316824530308452022712277919,2089601579483013497398343162852703047744652114068231850524833816353698,108158837879176643950506191402753393608966096919469,159524641919735272673393884258544393134,3763488853012987520906568309680,2341312180539643943769288318294293766118321,43243335325048703648575686997056434,36541956938209240966662420811063165305217582472115,37484279964356260222626800415054773,343615579006593158382684746884321713078,41863883893664529710301293429496759,297767842590622960051455434775854488504,5457522664087674674201567128358480401743275651216592817119508308712839436069724344666354405380666572271855897290385497018,8385602143602226139053596990448444654862904308036835928716505462312653015087715659136313301072876432200408000,25111374203151750090134929618366599488477729862756127109094337,65773283351306616706419712472256740651084414589891,147929418576790195823319908050552258239569443907381309221949912807085003600942038534134196751306955716,8238818232178861562310505606697703221905421153867172221221507970262639131610335702934173520210306141677263819,252570520663333108910138647590993304524,7258416744190412311639246210876745267766999681377339808720,9991414494102374362094068463009369012697045983,233962301564951795799691959301502409696,233962301564951795799709973700011891681,107070094093786744646081890695130835763606978691061906827189220,22392612181561399754918322407316453,18198502557713579866244847938665700506693540839,128626952999588363535025632936630347485101756390377,2341300881777161219535163002824525784456170,1393966067137429579963218947936612573813739,169496124072596100183526168575541025775,249914984625687902164817707545795009520,366248146241177443787292338894637277610542795589856114649095297841171103862229087349572606505189449295281712465240017382190193649,26936278010966315509361283783072754,370205900027974678770231356408006351859,220660610242190475263288186011679857652,28396621403532583831301600043310069,36997244631459968714779837960821750,26286993318060046824709805784013815,552897732264011644259923169119270037627506919733855270958800728938793816220723199038731645665296253746335980758080507,271180037271510610378452472757127748604,22392612131991309025996220290669565,4516285765835347066117178301438,271180037271496099874524291627716713471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 148447338359987414736129739655888568689299617901997927923635494888855080277144474338948823142712387721311674230203667036176874461698005322403047704425579630715938827814656823301754609869481008357219245891388114137108307894169222146137856264339340949414205534701679063047438872630471640648046843370303442312742794347786081731554344863876383394382780231363055719515578223230651431138052553557454452043989960049793854937195203873234525149204864004004555737269731825301782356742397970656551633767759743000616683920185647752175286300912635860574743055068165928000561876997635161187137880761388538384210378778027546985039008414972147830110381850452407896301750405251538904098285224222200723589425494301697532416856565388267662727320218134264622122035626527258884252329809633016177316547216495796392028892578023987275717265430230861996788925826747942289090006680946925429747607631949084773592185867565107790627977721393779611578551281961485326650150626656046845986357762646656077557306923297233216630411174214053069663697327614592725334141185152317255872638821568729301851832650900132374653906980857362155883875896028969908427803778168175986012161294520536361324566996007691598440540420050666724510540668067230095031582789118349680555215316694847706700958986195777059493817487867286312419919984224554055856904747113242055439104792598272271043102297112711235509844189572100921826260572045168512197738164304561086412453433826233897686467792755118869177785916010990770345181261621182068404596300823355542091900803820772677215502143172512572393100876607594229403421711474831628254887634689247233807876699946666054032247807240390481601983892228736599178832516088709075766069240451455688888319924009402965966717601844890479314418791879520938897923384572299487014295202388892572216707239355112855104049042214372036364315970822481171226795117770758056352405486157326785165973667143471695318438647168749560344499366588114364787382615559314683140363746437737743459154351264819860380928685686707084933915940516303402550572943787085255606005381283294409630500427602104170894428661219483334729859194563157383994682266025861433264534193368625896198461743074980842821527402299902642373614885581345907369241213622879461721079972767592946084958392208620166378732722257702724035634802323167315120937945040114379890664042072996395059604693449828929246438502298559615183418750500315205762626639770478844837914916819434454980739314622504022518421967538291863938137551078342787871058924877029649886904447549946679722731652039859758319972775907893732605466066982990714988133229495659129532595148021724742586818884990827726971757614565738165819405755337623898949486279668283935549030752887158758137009679687168776382261154023802564589476991123104936026427822014244816144135496302238546242849008417683443453735760394374729325829747577144748291570514238442660229386081438162594451758124321338634271194321181417027514183920285947351132330206812570910308650577882382085943739091293794773735288401867206343513987116134341022083402649720364285109099307134005179278833324015242286366871364589409382257227905465223243107942676119968497338969884995634900837876396910974193487569337288634415538366650291096997193088964355488647928495714546533349334033914825957535362379367884559101613661339133408118724191417323133133712726639722881602027965379274755930702165532326228555683188790372735249383154353685588531504643264371662185738395431925272313573870761692868093252090928235608372230258855766337079933370667897457918083617326200910205083183220138209926088765441662313706749518013361589726466412377387660879781547773774057911478207404277996112917813091411788376913135307528684632393050755030431650292152042659697807943840978175177314495705771369830576654440332346315855937714336721722928445367621276290445585227240036166685091134192326016003555470236043346035783001907914532765073118569719162591911631214)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [271180037271496099726842235054797364224,348942470242333447867071971596747676673,33103002166009043196203233568365572,3704210385112486101432948956165,200727544861498903604052904536343157767,128285755777828177485879983593840122889,233962301564917945138945061925138471946,36429148956981105958248067685850124,271180037271510610378578591142101392397,16588313339014437629444941723113407561361143227818208657175548611932030084241726144118155122940942,44866631352100200764527135483403279,8238818232178861562310008283394588144169969334436162671906567520010061905000977184881464787756136852059429908,249914984625692740376979460881928428565,25111423254985698341095803805211146194404319159180538088332313,196734181541972067974628985725641661466,3169277634155644667994081369117,22068687872975442687037827812203552,28559851265248772635991076624145442,1287202963437326636231403270948787185835954454936427555,30831689114788491990253233103576100,4040897443360881755720910543910,311059148824475478297567515156626938919,14318020388172696730525442357800960131483147308,3831672420585703273945420019742591548696688969573855614466540440085778290398534705,249914984625687902164925800543048965170,3288099321908715335158465961012,579287915857787684315507325528126650169952563479891506687008709688,233962301535236399153582388585734085689,5492984886327077421517776299143307908935086105301266570330,3288214185357366197390626135131,4912451969686253803995791793244,750430433181945815379398576720712732711729806218020373497479961695,5538208122276341469008511232378896534455388648958312786951829702988675573713317336309350783689656795105609578627807157349,3169243775968500065764688534631,220665883638958728981813157163832843369,30830500683885788242436133570354282,3307908780684068553995091123307,204715715527662235232439632857025092716,233962301555043439782094423179441773678,3169243775968500050368572726385,271179793743935201531046476143653559410,16950374045804965079883689620322243449762258035,289787362894078070596967764326000237684,13069936163378770895288750537315025535855667885306818960502,308697191981919743045161918465708297057170248257495791298212612713106369485253969811775945578577352346738187707005555499495169144,30830530399282434243902862874025085,24015403004543045903271312713063550,204715715834702797046487874998929104001,2221504870350406302625161279719902338653315,196739780002063761798353350045605305477,24015571418791378817272311907097734,3763492480381030438511077399690,149835186243697974078502605171941569284715589482502942488353694331882818408207827263864308904457510027,233962301564951795799818077683256171661,25962752060549764190503218990455951,28502225811452361162832354720013255841776448674962,5620408539512755027140146931054765458236447891,233962301564951795799691952692352556180,1017796326450663813898155357799849828476367701811502234,26936753373896624423361109497650332,26936753373896624423361113792879774,24015571433296865213048790492388512,249914984615784381850372540161284414625,25151990491888110851714699422801060,196734181541973276900448600354816367782,329668097554835392978500526743519403175,329669314667782341148691644515498761384,1484751216127785373920747068845963134423286490103028909,13070103765463135331502226614322835946057890073998031690927,206045106109607851421407377639230086320,329669233399483758267769845741233020081,32453915510861569230414072198470835,21905457970150020451226354687515828,17841886647813854803358577979219977094627892405,28559851265248772509883690526350519,26611551472500956498200073198607545,153389468671470368455392980413459028240967829111031431926118303305035352123848558213163726957149527227,289791501060241607873256039778228804797,19428882603401033991641357576848673432235422833178025463668726845463854944908505881798,1053712003611705592291315101163970437967107513019309262,24015403000916268444427422236155087,33103021987555305858152680600640720,10544766659305177203909880124860000036937766334167423392977,244591987919657471765212051955220913362,27098418457641015708441358163713235,265862394982954168886102676221156924628,200727545634010967032489831789606673622,26611521761939866039092088924282072,21371818454305396787824890041018775195207493786642352005900437652944597973099597634783,36348464991490261164546344451316960,22068856289640299525054743957773537,233962301257905187880734042928320617699,180786691055414826935007816193742937317,285804709508816567281951479211538980070,5486522377953713192277177360387315661870832872,2430953611362396511362986670682583159193576028837797529155672148739315208894389483,3307912409379988781548408610035,26936258217225494326579274665303287,12775265998220678804257770508992953493184820728499219537283,343615579333458902830439810956124036500,27720756757057295533929213614467219817591874303472864495910319989828197822,1633829685685189514872242436094805871023438418637463797097986120705642355618184897588975738304,312389269266093624316066273627577458113,354245508532341465924518042068999904706,134831242885694185532614019599237824513959914479043,5358092247137341008949218090436,7358114763638674158892936852637982478998680633103193801977131146421318963675833162591485979202340030209170886,7908554431476291264634568447499105581923114693440262033887409023276685430702466003984930278758213084139068873,26611551472499923282298785941790158,252563705030939839641123597313348869584,13248009304999474515486305502146527600194133465,36349019663581704354654313344802266,83125069013446640536068685048133990851918423097215934959677498325719954084105286997219749726348211320922199662049,180786690887019920381739585985157635554,197402041002726274903511489084448153064,3268310416200443119517873315306,180786690857339584503274565343962734059,197412426061908803462214283334290513388,197402040834368852134777561208724889073,889048989717713077809264291063603707935344185995795958,26936278010965872715445920715906551,249914984625692740377231697640869371385,121319355060043456867103957465123348651404796468730,197402040824462909541636712063574318591]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3678678058924304961248918992600435792568351843790995694031654524623775555081932065916381605191812538151033303686906048699943877706678696820770585046867727125275627332629153234140052424131580554698796748963789102744717034658100918126427989842657984851591357915819359667906734505065477879566421445598801022158757116311503011250442600877466923694712692644058700128234656112229702388527914615578528390258461045600625779750375220431639740264082026553106566427985498508836737402025124254707041442285141064022292672648567664054785398119000627697190126485640397974396184211331338347270207679627677128822876095697006260972437024035024906406155697222588574339863433700872735740670964976218306188366221880775734348166246625630015341699612815234593988817151383524593762213950064012078214072722629191295047137230441864032557532564703021525916902854676746585070487143347662242157482669168734817755827870548180649860272045965491247343431522801371934418120175168672642487219515295850424591079734226745145712018987512109169083130722216908012632524759157217940197918409485074356787428361457615672570066747461610818314367109340002952710277362670667962629901085206655751399474362609482675568597615008987313947184875497668582350992830931755684948204429236525583229905865555868219708989308256210819874041772661979999066184287568881137153902359875226966753624716260267075208075170845474450291744003667635276960573267213382528841253893659145563005847668852946694757499025237584438866916360480371236652130077645198137653661733733330177132254329985993415664422707136106876593186016191600423287302464582349278825919012587955051697962942886488706780678672207003374206029034998990637690089171640827777204507911726401267314476289006002902808465395033702098188819390327598227880373998676554343060486357559004935073744110884229230482231713092646333265371688035322568474433547252360342866584879890749916947536966464725644911047963793617826252814821055586100478998022496337278404772499502262071578952470793645219836579663615143556532544059756894003481833396963582481142895734334589415087815760037675348549323124051851653023390308729983996938623035247608803107597756556796577091398440214968129360505115956983928988608470352989477073240490506747197369036499672436292008497881742015171228517020801843199216393562031997509718456117872820343069519412471648431968214210293576759127565910695695746921809793829676156176417952288720679695250743811652494735102107154998362988110369478106975756876477437473171498799353410803984913434631493970850054872925293207216442268131903055909605097275703092176795148610169619887306261806236316448093155904596284021048533182859635298735443766250143846154614886189351390443521917349511901963542065740238366829377565254385033778405241564449867441020422028256628341728140107600694298252605281995493659185415369605417151784698660402523836678819743658698357072974072588718734362066870885206489286735708384238420445576496550375807870856111829078394445728950360348777716557681288500055018964864701420720453212432459710430621698171313708269911344566011962834539495441907633432470233451146412109799928225319738347913093149953351119727499171288346859595300960401967259680624000097233339289508712553919492675911306750758938018553006112351291713246136363378332549522120396666197125037894346605960250886535655166055904571977415270551958786747200750873740324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2177973983284185192088931761632634967268878,12132972043740226352335666283631421527484014097,2177973983284185192088931905767614252424817,5516518345920857878089835912869,2177973983284353555562970637712553850805926,18032285609954840077916004275969299977158977439297330610423619148982037573749082005394,43242859934308968200162970861477780,204715715834672573900997509266607873941,160783378864865326135390831065018459898945068507033,401546504414265233750728806486720291108759901489477426010223288223,14809491584477961043347650910018142680681389984,204715715884220399208252957143729348514,1617103563893021859225315186906667094744999,18032285609954840077883090569163170564669936391721320231015598627626892359213783293867,10348721929557946407712505632402277769360351152,9913353851761593621948738757270392275723742718106519760211210878704280471512648622159303987535836,18032285609954840077883090569163170564669936391721320230936331778895942413541357756386,147720483716750049918018277942584693265776118920981055332885432165309161818180170048184293,109053116965346824883084007314850778295130245482085252092517960269093132153722567112552877095854001039617245593333957555116864572112471379615462692331519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 371687699081170427693522258067417772423745483793128713232956465188159817861440254132895054611027459670904451999201441399127507733108037769326452572036526030337843783435490388344684738978770612658507713985002629771991546137425651437944449724215390279431330173589027975782705488123474850586958472355618275972659243539458659726679475265152216683343341353687130266464049429738935060354997512839339223629370978200490549790928460858745662984837891517053949861767320879558793547208645168388590826955730441850859482707848952665485118813816920247495981496199080188740272298536410585084812079048824467098782802215613115181767827710829933206852655318347105849952443543054102161699445233123163240681951767578383905108830183926297898444639865277029960435898749566179545308789807966077882187736054274902686576712841871321665136074204096735126548273076831727153743163316545459763875945643491395338099812082037896148296882456154695196791498087357179099300006909919691514267616285761004442388260364609647524134234692616404519441763470044576893504467494056455888841659036500109113423991417924447347151546783460758485802023448942118149355110035202368028955634437540125484799907003393360888890400947684050848796356680047643370003850421139630038346964338870315633104039047178183913497443550855407925947783891854367351769105674769309234108482895028178628107446249469903284886225358010392868264461880688155914752428284128196820803805077125450405594501510294510634461186401992230355850166393630947480467725780197749386914270091668840204457404006399742146779594492079105047866954849405172191931674297198065210029240931893060126556186748886301637417219646354774026910204532916436086499710358814018796419733869133707735775029735031941356394156861295128026146012375239192261196546332267861223018571218461670122138106041521572409940283929073662299036762344606484716536660946550417050349774868037140699064528852867501820800346100317163413551295488840356469030455603883127009334772213086538679190807245823661171966105194431851627112039793594192842944134767994751069215463929806983188538864446317338194975570666111821716169768088166517529468153711701021441382716520479630727146524596679509776592416359347173167750837178127882502734240530337662835223817245597788008500341950431186768357527837748208056633958177208444768078444011671165051798089994364985503019886021964081285978459636916023820031740406181940186371005184986277611883040304131459084139874187886200354130488159999459895972477841428152070449619125018680726927471278056293338930188799897570644398844424133679935812917377202439794041292091629178454195029988687837829909310747450929398005024974316116446301056534958299110645144691400496436822335104722199876179158461466265128665099335991043705569683690130584190250344983910322700039873795434798248268366405504748922704758600508976094934962)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962682735907564281258820534018141,233962301564946960096503596969291161694,249914984625687902017081598982059958375,30831689114788491792050864470270081,16714607140439362303886676357587081,389015334651524380411529873956161810589935104726499586830242742908846208032906,1039013191120270827102158770038207026509745054602628304811842281794493032697614427883896414349,353595011656118440685056017081438380174,46360584890873162212545597251303666352495226703500231854292428299685144014939385618960077083860420859537013350243436060582034,84326752191332070495926856821997883673986639366188319685048860355541396108064687213708902399586877649876731142291,29856974733472189105285956805894293,8511596061657258615620884644152991961167831529211464627799062639014569658222475966469370059792535,8511596061657258615620884644152991961167831502271239482157311312956310492170084775830034843803800,8511596061657258615620884644152991961167831487304731072926051845425703304971217487683630846288025,8511596061657258615620884644152991961167831502271239482157311312956310492170380085884594675622042,1039013191120270827102158770038207026509745056429594663349281166102646723537219459473278607515,8511596061657258615620884644152991961167831502271239482157305995800898819554738524501742410899612,8511596061657258615620884644152991961167831487304731072926056497885987446714020605412604133875869,1039013191120270827102158770038207026509745054602628304799879229832428789841480148945526169758,8511596061657258615620884644152991961167831529209637661440525200373630607898386530054507900018847,126832664931673684948993990483179568665740363735104168376930235433596478479655216829538464,1039013191120270827102158770038207026509745059717973347343814111344023644122709751387333435553,1039013191120270827102158770038207026509745059717973347343812732060937596853708348519774003362,1039013191120270827102158770038207026509745054602628304806525369791541492431432783562813841571,8511596061657258615620884644152991961167831487304731073018613966383610239648896942287924064526500,8511596061657258615620884644152991961167831502271239482157311313524237772949401424155801825681573,5541663859774537464635290229275489153962282642829788354625349012730523385976681939172162502166431547642716326,87498540587382134233515709969349007611024860522796194346226889338111955650129404200340988436202758311,1039013191120270827102158770038207026509745056429594663349281896348625453657619375453596917928,1039013191120270827102158770038207026509745056429594663349281085052243726032989678553626943657,1039013191120270827102158770038207026509745056429594663349281084992820185705266313748866506922,126832664931673684948993990483179568665740363110672400489726841036948383093209521671217323,8511596061657258615620884644152991961167831502271239482157310648342312599712148323926504703631532,1193853674575706740489695901829985701548982936901734808095532023562425307211917255248461861056475318821037,8511596061657258615620884644152991961167831502271239482157317295131328631608661606582677978325166,1039013191120270827102158770038207026509745056429594663349281084973008307307188256400545521839,1039013191120270827102158770038207026509745056429594663349280273637004035354141056570532929712,1039013191120270827102158770038207026509745056064219254016555355451802497840478601034076364977,8511596061657258615620884644152991961167831487304731073018613966789288147119019236238549416255666,8511596061657258615620884644152991961167831487304731072909718291813498258723647304924801865457843,8511596061657258615620884644152991961167831487304731072926051845425703304969889286081525934301364,8511596061657258615620884644152991961167831502271239482157310648261182961296213440628611591807157,1039013191120270827102158770038207026509745056429594663349280922713731478093824864825219588279,8511596061657258615620884644152991961167831502271239482157322612043311771272153059661541036630200,8511596061657258615620884644152991961167831502271239482157311312712881945918422648358789756068025,1039013191120270827102158770038207026509745054602628304811842525163596399447945193994013745338,1039013191120270827102158770038207026509745054602628304811843255330342130908080471488491266236,1039013191120270827102158770038207026509745059717973347343812650951111059316903107974714728637,1039013191120270827102158770038207026509745054602628304811842444053769861910977804068475478206,8511596061657258615620884644152991961167831502271239482157311312956310492168756574227929931817151,1039013191120270827102158770038207026509745054602628321148055972762140768476131858701476798656,571203542524692583048530223144151864025893172499250024606194001071446461453640730452882528528532292870337,8511596061657258615620884644152991961167831502271239482157319953506220278422889419794511556616386,5871927660477107762306750022196486720303232265443298706098509229734405249163260896412585427756227864563916995,1039013191120270827102158770038207026509745056064219254016555436571537392132715105243409522884,80118163883001361351406295677265861567195285250850874675537608980497304394404609805473815808335956452728725676229,1039013191120270827102158770038207026509745055333468435351103977479598496088856637614636245190,8511596061657258615620884644152991961167831502271239482157319953587349916837496101490300561760455,8511596061657258615620884644152991961167831502271239482157311312875180853755478094134245838659784,1039013191120270827102158770038207026509745059717973347343811839595294908965777850793965232329,1774681239915024871047839169308206009796762199281209153506978852705405830290047112062848755355352694824628359111878560570391629242570,8511596061657258615620884644152991961167831502271239482157309319114316814794947218517340316606667,26936278010965872715395334322430156,8511596061657258615620884644152991961167831502271239482157322611962201944734320944381829576761549,126832664931673684948993990483179568665740363735104168376930235433596478479655216561103060,249914984625687903935542982650268786902,27720756613888756069972988582513890361463084319361946401519523535335727343,81757177277072145103562739208472830194,26936109651122743585088175274860787,233962301535236399153384214796618801399,297767761025217561029904055645313179896,26286993318060046824709813300207865,80118163883001361351406295677265861567195285250850874675537608980497527412748289552535931568508125829060534313211,249914984625692740376853333698713788668,80118163883001361351406295677265861567195285250859102600549157576895729310763797343361255006193219746916171096324,87498540587382134233515709969349007611024860522796194346226889338111955630319945129587658443582447879,22124778550444591208909806031404287721620283661,2923872924840597328651607569360796778832142,6899415040440659799508397783291821669780093380590688943787059384439589761925812908311542492169995370868351249,8141586158628819130934744450660123121291832237798642000222,220665883797433188340466011341791076704,126832664931673684948993990485790990113220187872328226159210784441056402873704083385065936,40242826342709977006577748664558034,212690516020800142246590349681066222036,1039013191120270827102158770038207026509745056064219254016555436571537392132877254623888515543,1193853674575706740489695901829985701548982936901955487453416711558024921499839545023284374171877506130397,28502225811452361162832354720013255848373518442974,29856945022911246021895212789703136,56521200639529999903694767831160802725249193436184824712051967844519403120957280768081578425640140408823035830783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9060391445106451157123178715691569403180589859434267681935650119206053289337223318851406030713114028448967230188766546335212989498850971106187344647039998472412586773674848138509988324613274137049267218032894833498830039943682436148002490116861115194886887152875557984398590858262277271910231024695439475152848860996915822394798771750890260564078674994410438265081446129148802229207157228294960539158356287924112713099067571576584618649727233259074111613671403327537286485791245224432057535358083348578883023294225887099450520745941083553251631822708462467712450405110614129088201467103324279886609490774037640812603644324902170692273890518017166718809827435573104948055922354620627000021809206796263129724671837524845362287797258798806261201975246924292481575148698531219712311054106624238803073160959367284460176527504120769505220527512449979657456580537936423400312838233386276585360046923457541277169402736097685117025258770044339241306632297761675756104751643739888618802891007806442844333238301686027219202242545345344786419153053766047472480223172772170619489543313779048576786146016719097203738034945858354038257532203156625626258271724051130314824323086440745441457617747147188847068753351605849857342384032065504434464051817848448148204974661056695038822330087770118576837225976566812227081052496000978063205146739429523067425447184975780366734636650311178244304656154762220193794813622292720644992407107346991053269542269528654161824085512169879877227325766356352184166210021534480183116226837035047090654115775925042849965623127823041257348079705244823415956394246280324302876697270706527380621166889897976906570255331046487563028502863204737733878836274226948822626480007613179538014882883902583324889071562056653279080267099305226717704515745417705242641605015599104701028988793548802185750688771964262445303973175813128483315650664378915861829047390199173986271277317249272578217628792374844873449745168886660629712601906539490174697139813754285913228380544456680178851336379201666598830555623071848738685332951946286286647817304110567713230705192124846378601354614929576656401159389562048683908665871494765351234866294911786490736367499815753976799262891243879491414947357882701000833763573963995625576002122500639010371410060629427047337432344490104065121908573687918424494010351821786982249042219157004728932406658678449797683062243800336273034992696653042890207695741932425268556208329314460091758480482203851688496677412973910669084657655330613959757328078261221097594398903512406793845886771962876218350793478605637620792945722483005237263538817441819824903719630253639898187782114148153902760613019600846076235016042098526299823806340607123592903226236856365047078761326207885356961559753118769756390586340187834841975103244985737437775697405303306135571650157714489922377508403817093254523527746519879644194851687539392650516374861429301568151330777874758935161065420513611966615353637242419206450484486625141605042139473111737984592134944369742540086250491471558253324760336931468316857778936295843873859602097245086776632740893585602804044166012230317898298321269489508818881095526140573761556089589422363616583764768555763791258197496987293)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [249914984556359633187377541878862586377,15482503043417197869750242979222532972805198714883816669825502568502215302201653436953,13732644744761057487684876910507345079902993519765057774108,66695873811487286320617426540375675696233709014824008359715357,249914984625687903493091373850136683038,25962603507745050016921226989838879,1039013191120270827102158770048081259106251336755251062772667026022685882281896834153184338464,40242836246231619959596417774166561,223313615651037619525636379660901460961045453842254132963822150140837208246046980145521489,14986323062073755067631487555240079354057219986047993147488118075486986190411007464468297122161490,826535536858546849958275367816762275581156339205237982449101744344403115059468559190579124095194442605398,14986323062073755067639629186581981308331697464593233964731221287750306836299699522784516517241692,2221506862569480361684033648680462023664565,81963648875267608203083399012423966946126143737873849398076342,150115067311296267065130620343770132606564692244925970277770363938567800042948572565923603094595281919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17220874340746968828695921941675628980969771365668680472620738837838618346421134654131178383517714913397318018059067686113842404507167035666452957984621895448067500633681529770720737317061298402432548621594271488744752170953200268316089508125607520342867819946377228228207489269235102391314569652432546233136947745976205176253421195996668009789383023261322157946329503181111877268676681157367879337708848548041860763455487684180389647823892037440672670114805065286901483969145685205813278251761987036776733750332520325306723779456401888939920516535607189545416842922073449842904456035554399759587976799803327136323490155540529506241961651482996310951212477668349936593758696313292688459298877497324741094714833064244557290566254944771832589708916663471184870889834967265848082688801920421473865545505699602157711547033694373885128361987638847598232640350863323354561230317924087170406759985229860062253591152425292296888387116534909770677146499286480382052821261978630115149475217940572303592186807643457478517187030579233128459281726632336986437304150758247204043210335037943447958154926895605519000986603782679361648207199412008359079885212913244816380300283021133949718834160890293314724143796698436173739239650532069876556308016821183989379646807955618519887973211244330020341011225525164512135572684352279582710362224015489122726452960482635592568185175812878750817289638971874084215729787186174830954351481152052046513620775327060118869635778560099192316806545294805601883681867037312056888618877610263538664660123485303150120739195113136125229557839405369873240938807062777297238988625192352576035268929069126960872126982498003845584783789711167053904612970634895863954976474664665195727016178593657996545702156831477741255770934065006709814951673089490136875582848964083788658077880884671846481125374011910480354252926164597503667474845847222399756247982154149445860920753354275638328303857279522945833533539136983070913226857454229701081427811753536849457895785431751689665366170224308610704491882491455305748210661059700161688445470504435544049529439970869487513532157639663820939087391006339501773099528975927283805719192457681209828621660641891200602000376602062048973972823273704451301580974519091379737606458764099078424930045093809668791797113758716540072914356829489256289542410726696837326220263177616843013441921382833226107756330354526956723441036547901997729352248313112776262353326003100327673504241203456429008325389950530081954365851615131289514614182968713512066532490122989212325022698639955189739641678971920695679346428436956983870780460398791284127000759101408528423347216303252465539079927167737552931013378007922051825762267495237822716374104933589302032926815566525219524866962463818428769120838296713466013475741642680758064489114145410274039350636832990098014900029587247196400688152586767770623119259016837716661412548941526335564)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [44708439416054711696023066676892061465410140501529365701531449392133862792534393281457516257366840489629496281068490371212291,12677856786576779144408481215155654810829656046917824881822,546372598263754740853189780867413812651339093398211302974371767558,223313615651037619857607712566345169821841298227066620709393846839281854997900672001746363,44377911264201061061870574558207568321917708940788276745997154100085539435438707801927501271718682521727660140292896171599309,14986323062073755067665866424280962753856397013398511179602691995350987830212090830230681498527182,2836665594076476906262281590506753528047055,122767958524508201514022308381620652125699213038628037014471112646474995885652359027922167496731370971,8239223627070921329438135190766689820540692133148816028949295503737579930794298465822654753383192017839957469,9078983915854988121005944409990656086852501719794824385103623088071704607034670403140071559636446,23418227116108110272189457388782311002565879270,1005715116232771186804995700007582612094110019470815127393038938527344791056938738981022222812708411123179,67492398958009233918415057914979678623683428706536801938074159587394724634498275643315283555731436930704573834743,126832664931673684948993990485790990113220187872328226159210794354248714261695045560280568,1039013191120270827102158770038207026509745056429594663349281166102646721913743840405136451066,66263839308275781969403,36429733349312869097319696470746623]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 309281481388458678379772660782257458188689748311000370524746924075028987143510663322840180111662444577571347918612814986525247693804448008499953043545407045469698785341743847262488619895616251777714316829897396536527865556964615904911607789903368858535648862857508958936577277043513903921929362179871343659634689477475358939480013623013081803014345916900672575920557560797080254498156338165837513266696343342709602931482094914626629343528758109109503044769890792000328407055207509626003411039085180090577531748646105313876751563520037230287975852756125241624905860307169876650678708843004149578278920293873266799397691133607934170272393868726424340085804119968531553157118099192700792688337958815419019222147101640077578806910363371466231580392331354019117882465790300272423598921126613558108699385340181341599599948915196163785445020212868077956324588055432813481053998267710177533543967969836170553908777259667735263555112725377623307888679363356668851672166394582704863258221651882517778235305797197489087644841536701748746010023429706105548388545092612956752437485285701519567801522598903782998772292463689673990624727550962289343027516273461696606122614143717428504854627985582575593765191452073319416632894423308642563901684650969249783630296809310201374195945059566031426002055039066151474551457505989533171276490692813513658213673466728181580008249694016316181701943541086781219993248114932875676108930563137318318677937994244855284082732525888170562329339287004948732273053930291318397833001187851691587507635126206167089909637369462580878776818029575742294601903278228930346929167361174108449277774622146128257665388083129595299289480450904579516089549554549804693507129235014707920678663510295496349066116379768089343297715615401343830714519733639628054649672375926707701332110974555473554492906987926044371146255803896731167239133382799465504711370347200537719065908688771124156486521997019740716293309068901619566037692849093824792754154582169138950711415342322474652324814799667006165736676754083456625470903557214815692272363139066933901858927126709280241010909136658343078193276450572665510712022397509133523106915785221871800013114672013710497794033202183566902362598985586721367857576117035064735976769420972108094650722879531597845963906400230930784772500003972643237342961771940967172700723389796810281656910947262883774437805315596725383608267636331143818525225066708799890678566889226914727363381687168909107134910171142023136825069934685972554829290704937091797966613765951315650334977564255096447409433379269396871924022425438223315056790175532857537654627276261551701151682719927021236743413646055025003646186488464324494799532923536659120943334716359930873821614889878707283832906275184964398964267704415087737544860180735692324821902728360625258938368755184305917205814805)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4446988934242293590981405943296,83086567452874292209586263389951501830,13070465937260879027892581157641762975889310898010686858759,223313615651037619525636379660901608098577039927171872812571110302640548180096765686556176,122767958524508202242960439036120777553316889379415636867151489496310646171258382444826824239545951764,1829385139413300181873522907103601272484702808578061198193058334445230008511790841217123722892,2177973985961710871959244331459880534517390,249914984625687902164817711947063207678,67492398958009234485884408969754145111206173316012682438322799052949452112181560232971150256983078999431315564288,8238818232178861594908552451590650115344943229444020598351618813692968337317001954335438674892046071079479147,122767958524508201696525509449798555042245099627307785371401276744415014963497797907883956225997645714,1829385139413300181873522475732932450513512359964793357676202733328431623136622754103952517021,67492398958009234485864038609808430457137215246028140356047249726831574994244560265500122480206252131892877961215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1199085750338481397166378991021490503719855482847809542988167734658399083139612248943196962997037415980249549229067525193887746718370036032726595698795230451136751560785391089956894366159020290464867494879603860409621119052123377599378471601106205491313319351268521038270060484739861499950816126439778945571563963210828610452842980354027915497907281979233800513622536403496098277717465706681638536436698198791482715343627146069570503341104231715162077072534318803095728744706529426879946162303970928586339066303508454878203266856345204448458326704953606289655180612989664973861429859606234770770366247139221585174147856974909733168475315642290311314916661756508444108879072451531906565214993692852771502133497406923409452346417143335792750642502482945337079487294279129568755346154869873583792769652791833923075452907949986690575276450704149732788590259523719170321952168482285233268409339247173059247128690970781533698923920336270754891523495631531802016287367373070096864901300861703090483240070160423462756831408407426778493911714797420361595356931547957147492104864533227322826107753123003155764328906670732760229184884695354614497059550225473152320659274574605406401690235705078101598467739745905679597188880136623489126961325898495988575761150367532901795788917337234615052783223051861849808317386608360777517464083791391177034749409334889705015070060024464603496535828933174006816399551005716624381426786087082506313581081743474819905496222047953077006580889313162531632934484946765020787126831246295525895354620731374881420368661007969406997962338544495044896805734361086653132367830586148824139478516717045284552841473830553460118288373962900531493113177540560697717144892093164244144037460458284543523604006106420847137620186015613097198680057683955914286186179501707641877819884787783362488269055621903136730175392651719186825338548413218663526209603805525359002838628130527167826034596775621190720372169297005706211114814317616845151799590466249136796404969973527213025425601066418450593130430063131819110067925914763292166802724288709145112895830832186106256839004078558581610359254543253195457418749943044793188367710271423963201239435868860270979966832973799678490135890400326501038998199611624392155708671166704654478891401991787353346588181738404254444980149082985684445581128282280364046044391040938997562302195499316012203525132343024811423369543565753490150512229364837580631314016610398781315598210123146413071780566943178474432194537891344387504220528695204221290623979240501905028783296522607776564539542513685520736630860177023195475021026083783475349020149504593601361874019103603743742302122480426743420937137025605302585366197204427064861398488937024386984475426856131849519054427902952757973408913839967277630788262710802849117999487292399786044517282584078017064277374513280975548)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8238818232178861574536699321969074417909159394627341490555516503823472199924123105235770625177696519533471753,1350323518509736711823613249486276686948381,52096037247538046281808,1219679016040707383843159243337280572008532,223313615651037619857607724088492730775575239253514814169458341470752861820029593479915700,8511596061657258615620884644152991961167831502271239482157311313524217961071003219975673705769141,5538217972777890567628314569137301060958341558215491416720564703719992810760817400376576974263649068999423153787767990454,5538217972777890567628314502387706188429886661983640722449046905299395375063213120973489527827085587783652952689608861879,1005715116232771186805299427297478176840632928551634057202437583374617492028629974925018695973553221773500,69726994937096262579166287004901310145886875666605993838189620538442412371228204931268770320034670783,3763488853013401896058120710336,30507200268063640285884836541606081,126832664931673684948993990483179568665740363110672400489726959879192154489715911987144898,1829433877333324203570942947875460395284530019175376385598762620210189844285493800879580621041,8238818232178861562310505303066751439408392675994449304831289058860439291067550444625925501154999361324820759,26611551472500956390102677898504473,1829385139413300181873522637492612453417351127966883879793986775151273979273117316412535319025,1829433877333324203571274919239634041242199021466647352695237503379716247125186146902302894584,406215811682997069151636152438046949002387435581751049791878105111644860426751]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 31741626441396269339533981235713417479243184078507478241470710299145410203699996196542269219430601247581526268650106430033974030913777160891138443388867838273982179373006177505740909467524816702795520318436043163399510874564895900668018212315990173731147585303898022387600281788169500808671363999267738351526074620322388584421948418174709424378929490993367675558768331925092383056763418074717110546381953623380923275665672864238858605181691730779833254938572170327902474664825727523241886889250936538261365849072643755059957011353169854943597335401282490114033942406396720456455366274206527200830052936220190260409891822207706785701963958082015631849503515309627336614402246792685165805889058586083489762657692246947656877533403710950222340633102334857225165242520386491076902510392032478568350720980087437511070149262477792190186912388413184404520317350938518724224092570264262118639681873451701831090366724013254283384046677273299200350211469554548023844564582740194851775768087979106347510463939351771198476764739849592294553030310674994694304010263193296633463834903620632030115543172869859879802360271000949542782168170935150394730970002854513119057258544037247091005592457337169371162318163607180269261887799022636458419218049814509232515482470142087644531457618757607192580978661700746968419853567596954826821272491960822687749572377277874453137809104343217872795357089803831681574209266375502218233327629629282645679845149329925243973130615002105568021860028721742073273733111435095423081062849422730684344728816371336508965142475074084882014240728697413971604510235781308583309735720541589382304805654391863943580428993761471925265262527856980363659018372584954890413572013642283563624588979822156207480047184465189689637154580422463574818633716925733527822054968633607627404222208650754834185207214945614541527361160558686686036281010592526185832109940087892730372234185487474421645223662061035672041965843212584528794210271569816663960627116998775964424841991625961752465886935810504516005970278491765631727329305353067882542432561143753729469026710607882489994836673681883133763288807190817286615389261205751069384381147516709176254678553813515390897052180630394657210140394314985656754945890459309592329143002976565724104165901446457568528394474558381759251895422216772098893962921641075313629320785138458659753879087570125100415058420202935485248491427961660637339325114146890008626266656010436241256561409395185938421662045504275749198349390497027237962698701890929178468826565571203034222515768000181890852789770359346540139312459471586578535315669756134864964193543617011092150401279907325533269266675361205348659196014841878289718882740703252566298633359626373767276616728270294473437122277956329092781930482475553439346552300411115299542384294220937970777803491646620)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [223313615651037619857607743834547418630047745113145004857664401263583249422987953663224335,298432375498500756487582474722216422061,1829433380010087793784632763826117692172550714563610476954067033933434719745137462240526576514,1829385139413300181873522381343499631180523915076129680626773352389013851083220348688750717841,200602340649638467309850074452056441200032125430712,1829385139413300181873522381343499631180523915076129713295211427427273632830852553775654218745,2978151222871288544890994008937659051950571952456816891596439729254513426228417307287291901663817655580341729322989761766262067801087]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1803986143972518863285492793733085323672205693435021449737265953965613570024929612517158864529805363179335564656070667171020054761154905419670923935718638679976361639104174770810800324954272034761677827254820941828590825581119858931358765574853997426465042641329452119270611171479817418669490485001541876149103603378636968597682432911296073412892564727440471382938917337629794144932944315506748925505579749306586485610501535757157866712775669520103422924935093586395155291092012393063615202724695322421817123299628045761926650133527387685059431276274032982849314934243727487610745420860835498356058965689121317425727791215116546035656866648516536306916247891333818782625013666514339856836880920243168482692467277418942992162337192262597479083435018655387690584682372036597851698374723723773519677987963024920031016408886648593477240928295221687727276336471694108053433978833347723997936319074512833702044675344073211698555974768084354232989088450536420158874203308188121714132917617842905720660776947786240683189720483872864181835591610564726034418424801477484387581605301998992623720929944637183584372094627320366076793355343168722211398927906671084984586051927848073160805365333415369884470924108631527578233058619038045160409289784452804680053529172997066528787006537288779318797397055245833417338364464713820333127101133111614922589919155639845028069853421099740311139196738044239750066654614120482867793353930396344241777588617908441235843977470987890710887119551975877569981013369408960056348718998670906982577534627456545781339092752732577301569935359646423540498863087099687543669608473182599475651452672783559858068430657662033538784053116395740479347124072082102346572109723422535294240173448167732047498895577930251426659823428679973282904122044969712357745765611883395129594410686777553574798721793159142925089921430599285697157422395464948986503745573052174974958783351708642027768614400398172948659266437947101837619106347973735075889601122355417496925660116876450038148128146651872041066365922112519433518219051694398176197303691379065036884186766159846266942657238339873044898725925915465918586671564562662556195795243663339913149879241557096830730666448571265837484037686500958225018910264999112954270479387877634809133431264243746067031465381174757534064703354094378959715349692442401562897044903017528584644230609640059047308867675999243344523149082793034422333659671588790229033400950649932288889194198962397787522201336780555642176874183140524064223675790092896098005881741960858577202363805017291258098664237573442838844710233589757403767431804177951434617868251910218791442882627377859876071980018140428100566640492066696912591928256596995246700292720579023326737079447521542041224467873957158044)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203542524692583048530223144151864025893172499372624249463272229115789484490709625339000307791264066861,571203542524692599462564808042077131647112706683474937980572552578480018676254210174934228802244419104046,27259962848027053205274378975383931863017736599983717212479909540887332625893044628938,199442100303367860702178031749854134216964530821157551157164361868878122387697720348487115,126832664931673684948993990485790990113220187872404450740251752380449250646571295759773132,1069691426925276478632840244685,109371047835212253477500122804452677691236913224850988267370371223700495110076542902884187267645156814,74375036238684062687280696606643454663495694088559201362768896673695472337450143887647954304378187215,1108274403790892104614983448485187510602112026342141648572219615243128003788502006230639816144,9078983915854988121005944409990656086852501719794824385103623085800054924385054749573581029617105,9078983915854988121005944409990656086852501719794824385103625082238216838067644517535148255849938,9078983915854988121005944409990656086852501719794825009535390975275099003683503821487100194303443,9078983915854988121005944409990656086852501719794824385103624417624238757487368075747841093512660,9078983915854988121005944409990656086852501719794824385103624417624238757487368165839627534577109,3763492480380742175149576859094,135287402806505383864133721738914491040296878215593462960476027217507885402726673498090967,1747805223165612392653747998189517231205848,609280296867299841534203466601623180603356725973476977563802801550915303554992947488634007247849626119641,895967623866058780487681028257918155441173031827290653293348324987014944588551951777176663827713389342170,895967623866058780487681028257917603274487241364906485451748623076950986970642223629189708966175040450011,895967623866058780487681028257918155441173032229123244072711310759440401883580222195479011577231348706780,609280296867299841534203466601623180603356725973476977563802801550915303554992941442676671543802626944477,609280296867299841534203466601623180603356725973476977563802801550915303554992947488634007252248746372574,609280296867299841534203466601623180603356725973476977563802801561823613264700761390421971980077628501471,895967623866058780485738337121850606575693332034747416712083042768714058828797995858337264285845263855072,895967623866058780487620505124189568138595834635305079117759462598374075033974196651689297544494423584225,895967623866058780487681257991233889234077950182885993600137608056165974560497851314543334082524787879394,609280296867299841534203466601623180603356725973476977563802801550931919067239160727848176928140216610275,74375036238684062687280696606643454663495694088559201362768891229177845030974933883334132807837527524,895967623866058788943147611403719670478439059920517598580824420442205832248503420329786798697718856396261,9078983915854988121005944409990656086852501719794824385103623086043463646670241392646677491461606,609280296867299841534203466601623180603356725973476977563802756949424906493746664417197588065109514759655,4575717769086439512511479328232,30830500683885788242436133569867241,895967623866058780487620505124189568071192674347039515298148417186771483594482141025026734284970343378410,109371047835212253477500125519765332430967680830662093243263719763759801114858490732744421311409925611,1108274403790892104614983529368320329292750645954621378804144877891892146614468844879123426796,609280296867299841534203466601623180603356725973476977563802801550915303554992947488634007247849357684205,265865964756390814444975775839269268974,898207368608236591661735455644284970580893631970604694196113754345833128819839566709006629752777723719151,9078983915854988121005944409990656086852501719794824385103623086043463646670241392646679102074352,965399710873570711014961968688855661855848960597037511579105039413812826329628772961058244858978083384817,30507200268063640159731261826706930,289791419692917496797961727574533385715,45191149905758627779569257373937140,10293792992105965636709821389404038534422197188255409897103503796867358020954488523841637832236975147609861621,716788044491834443640960696068907070349515657402746424084290677457813140766969905746140048848941102509558,2700778631646068262806372788549104287788535,67344752702306895531339316465418303780361461124415736833474588435547935921920888906483106791796243502229220339192,1089025877970854542765307490289931181108729,1193853674575706740489695901829987137193106200751720506172699823038103429557193049036610144268923682532858,4460688102808745235149595802857950492928093691,10293792992105965636709821389404038534422197188255409946143361104575801488421593392651531708036627057485131260,1263271719916741504847717972705356172930557,3479275611749555806009808925782865945187954174,9853441257835871906463135096440921409991416076211479505131996681165047376020968664483729304093243363660246527]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1399531573889431521530246546397192508262411055325459659372987331385804785230497043304540984911175872078532900435802700996395690805547675105122617116809015206249674032559125291303229249858424842552094278985811277537348964313109303312414505579868966062106133328635759728768427751301394740913734565534948078658022041964940202731449604637963051172252380555412895151569113911704714929246709647138673832667405295111804285906154589023258050911796655702961119515174181044699991608722887856577516784678302938374199896335193199570541098477874042725834295277596785805174172795204579635092789452462981712670159066977816466711982775384566629324158307372165636353725618479105878955235142409070590237953751504135225707983671322395997316010843918292078464357121901823021923504844403910075029188570271225344159647515536347142487042543463822328451090887922881742714517440942861127535930334308862185190900069404813178115552519642749607966658043213843360517745851290079523605071358513405879380275277876439028151920608722743514475597870420932758881369277096986082241377678641865972359004554882147554472402886210374508439045939691553683465275431661590441804981077714815800715035065626837281630509877825238955505110126878917452646588178089925465184123225711746392682763804911770242409682190816092887795587643968594682815842259516415846267573709323844730199948117130415681315030605084682446912010704977024568252697909721955743007670347248362771746361954690902123827764288444349823931799006730247358804308695411274770347112280585423735703348800350849931477286017956539202830469634658409530501921810673544350859314432279600810602970355338076748419501618578197203793989223506316490387458088030617908269157438048237793644783457875194350641624503644160374333350006117801389651609725249894100525372907813182471631750195530792608173270082293209061891266579508400809945130823051306602230275264732545904461186571515070726146610272479174913342016341220469073402234980859976098690920932386895543303391803185111442286268316623435139853756720933185973742425302227963094894763865463598234781447147814564662188738516268060833808963244002513743434630292439226966936174635255957319301342445698724394779020040293393545548661212136317069953395334861846185163973790987477267071188985140362769066585726526251749440850660730404280978677213394767640964933271912086586405519270068260704539396962807912530563096281725672126291408328374660409229610584904959960966003678670733913379893859175666428824836919787698119062798689261079313057773560228590595925838754343084016362443032319883739840416837146582423980963625515782094747158495114156078326142052448091761525089777782691045423216012079662708892681626285823753895075264135134348891226257366857240121979087448129821255668479356900698628451494147217594065398213669386400099127853861359168547026600782238421364203568505751021828017713648617154117948192189179315180519171073882552802800110792368680549929284250025276375124658094056354638980175133001798633676393)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [80118163883001361351406295677265957911641505763803909214754872937088149872087248306154285948943605817910084349441,676050796176311214478578031296252018366136309687294041375955602630154954450303591478803301096448016083347263631502850,9780049302124189618091588827791242867089268219098007162541212033752096016620282365053971585072038524762566147,181245382982189701995932034214036922864512615755268,1193853674575706740489695901829987137193106200751720506172699912300986548086029637196298673861504945729030,9780049302124189618091588827791242867089268219099011547918598337023399007709934206590368638872881262539943431,1676260545301552901382340618968583327043327390255230472,2743954517935756747698744962018233361321865967962913381595701000791937784240559281247010746802775557766962093326816357898,21073691125901556588711736313573633724908456267122180447267046302500264130153109218051956906096978782315716389983596463631884,3644646608061215557779493006863,5516497791230301218431796686352,1023633074170193620489940942526844467503019225385495119557011449954897466722900939105697406394944041627153,669741501215052879916647627000404743663122,132937729244489079927405699498282626579,22124517204281469781004442167215627727972871701,9780049302124189618091588827791242867089268219098007162541212033618302437123539456905160264879041072475516438,8141586158629577470618333397280537968595556061819032415767,3065359284055871379528296362861556567109854061060004359704,546330414350060317990332125799216692402529003939438540164006260249,2528945556999394814618228209832469615703002389679203606117641008197839410974616467733701918771974514708418678301902915572413042372122,895967623866058780487681028257918155441173031827266133364694470765281211036117546830238764001758451707420,1921986594145951935965295767297415696199201,2009098880077712182611919666799948358331940,895967623866058788943147611401908983453462700837997409633084280856387007744928813241564840165681228000806,3288119874385482509203531804199,1921983935365441814892974800071802889547306,609280296867299841535417768058989283242197101740000763718793561532440414460769631755359839334455199247916,517868495747633739316068673828434169394259583096172082,8656052683306421775560640672904329952097524516780679212596,43162235438303830669456293060062773,139213606577682076026877718164925830325994923634231,8511596061657258615620884644152991961167831502271239482157322612043410811311441890399816010280504,53062953329446802566119479202252795356273642800380065308592258335360528662493172953694478190775455336238405496377,74375036238684062687280696606643454663495694088559201362768891229177845030974933883208010028038598204,3179224680523241618948928613950,30830530399283614961624373072932415,5538217972777890567628314502387706188976262287922127023645145566593510067556390044456903768179157828022719782903573753408,916125326545659018382698008783034153944267842306738785750975550540363714497518783289917549521287554117191,1633829685685189514876659796399565858694435128202053289492624982681125416704267645511723494984,7358114763638674101850457684602700519285644633861670528092295729761508483875235026207788711891839438320414303,233962301564946960096503588171320635059,10714348990231935028870283401798786116632447781220807570676260928496543781391874239782528074493698,3179247645981311208447523860229,159656241390584929329747451898108712205219229604663501115058762085272700846417199493132043,1307903929471671743788800554739784977763537022889198964670226804665792438163973308913897549581,74708332748519492341043015866852890108825151726527156417630309640779613415730830792708947569206744025114418982855,719027789234012254319998976795533010301315430827121305433450039986094910745021595813498182840765034639309,2572472061266912879321771791059919447262077958680862440565724127543419463253471659075021636404267509534020285887632486358,719027789234012256309291922452772092866175078949337632242882128777559214393543080961643619629913950236636,1780226579303266521707429618811561285520732827865704650160180695014875502112068465447756714419664929938162706180186554283461152190463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 196256708847953371267215642632641491486171915668998869442043282964963870386163739270446114721297660542476638937826602297661775162511406179300781200283446382033470042139126597504467931060220560733489999605511866696183496997406643657090724987093104581231617609015278834670912287722161735751098065265924133114376178947750771622792098266195520258394187941448265201574249525269676669120167008593277734973037087823880558562110707704636042221847377665064072023566832051379032649077427569579519336548826103881835067153525328375973496513136419985575840772303240634015025146362451482425335460094434610181239151605596382965791859896618910285828452853640045095451719723222143956870473214589767562977836907175427697596280029266875854371715184911440241904274656466558952988246920866548818148712426642668641591215442604861895407544005952548947435869857106241070091908749375286763372243737317595714332221092979237503921966831391506000064043696278409807821506835155104571685852367525566906424750103087577638571984591073997145613864907353648273623783628373312664906449680191823547733669215754804059821723153221270757816221689500396242721673988395978840788208446487111303086540265898949553775701474032867543902100978050190769832289153920830089457039626611015935991764357499315227121746293930149331397899095255225624224008564364303328644511818823283607884518618108773623709669363925180417893282595603237206566371488026073393265617929226338169999664512205524683439989558146280382973634919975317543546894172899849679257724533471832235902787757442367140126304329998006989092033911054772317900332937554455430296376615523347743335231242876015247355996373844737308565847021055677065486230815608897990564416597760261840255876518114868124575830055178843137294418749617403868775155676707240944856779869284745565344803430640868384466570299666990793027699620670483613648334329454271924036557198237954943466777446047807862963732389270816813643571078864106955106666054174587247727506969313261770290941964584058894122393569916545230471937753614819892725221451537593792242449454499208934920218313665705383393437321166107000899866865686221487013721779824363959606767717811779328294848244146604837746842603558945460542326513466411504941838505323367976982331398565572652343759218962651616925973719803912246309325003575615994790972022709944083381159488370335019747206956321185957533902220255988970892129195842472143869742878719786711605726165580537257779598823469468410417281829674628271568015510583675908640061535209060948018400141778535405350583380448211711832915316263707433022176865624571429414674319986416256426449560776879243273628408383348976863832065207982889127407864952995048890540300102465033409693679251681174160205102472885721637082909789331382750788897612454687440308996064532405823983132632980797191775178986107535646545864109956825481511330726380904322752237373659664612482061674623002734402843269799174354676206269662567389771742349402056006702360474837718117761994432881932949554697690002971417069049204311486687766113323110)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5659072544369805897749568422364703714938477163782855806297687928387296161586522001243752173347846282731092967921545228435,26936278010966315509361283783241876,126832664931673687157795474145022295687388563557924910122030367227496156451688214895374485,916125326545659026838164591929740294678700402172376092715304696630983630844325185744772958512225141764293,26936159180811654735048595537801414,19489287279124136921596531348089856236448109243775159127472659901931715485072210637014,895967623866058780487620505124189568071192675351302233174055776735296590650405552760589905921351052538072,121319355060043456867103959883122723962839407636697,573444380992454975660350509526900096604490689806340386335195813313116396920763193018598008412031076643034,70000534789118039021038880557703777826948540380307271024734043058494212103167105844416111956126183643,573444380992454975660350509528709789710589949955916078800331747602952697302138045736454063563705042448604,69726994937097757645285697759527319378692126646395353662209505239457887791486985035386592537822212317,69726994937097757645285696854901635692132683475066930615342768645601469409742289747410458027806011614,69726994937097757645285701378361405349442514270105400798603466385677898641991001093370134499655004383,60127387775379220825131312870091735368535646406886584994091212569537746161554267720444532513484976007878036009184,70000534789118039021038880556930741801127121456440425353299048914445783346744694916144824216048480481,571203542524704830630180480512019981482108614150502389655635690870103062092718830486082789478499495293154,70000534789118039021038880557482800624091240161230282835573286655677745248907752042074746214718484707,70000534789118039021038880557482921947144862728073691780648872297530532015252223785782967946019188964,8511596061657441118809289719038252548816165185096452059832131710613373941930097833680562045432037,8544987156874760622685410224207736577598088564277614988775288074033864569445463913369606180417766,70000534789118039021038880556709818513224030592357487512505803314818557862596880018182784053458088167,8511596061658291058709763557809892788368821602134729392149650328145715757637513592557862102610152,1110983119115127993157147885819549845254120388458373548399276609150073531081528972808613903149848730906857,1110983119115127993157147885819549845132797334835806704990331533564431678294762628336870194928117430202602,69726994937104720352950383066130821873275257167989879380246330343789873057654900590286544393031758059,963159966131392915260053131027495734702646186804795388440462286758304336420923879583943137972939261063404,70000534789118039021038880557703831751780999627872399344426880333827665281633257102326710791749873901,70000534789118039021038880557482908463877908763789461503633634734200439797485442204364670629159481582,1039013191120293105323399529528119187270474851003908987121642744985666322901713277757832671471,69726994937104720352950383066130700550221634601146470435170744701937086291310428846578322661731053808,69726994937097757645285696854901622212159349899747033281835225135786132591170078477124217476000887025,70000534789118039021038880556930741796187996510154886367636385678373677442567388739379187587645288690,135618056532608397602153847846506888457774917255237384276882033359142762975265535035750306989203370227,8511596061657258615620884644152991961167831487304731072926056497885987446712692277687719422963956,181236953251483390142063078639968890283960360775927,28559851261625537006045940597928193,8511596061657258615620884644152991961167831502271239482157311312875180853754149766409361664618783,233962301564951795799764034488533233955,1916619174176656606045991485160230864564524,19974954502180569189326396824795735963108710953538194007785613004366441556373512761653,8511596061657441118791193560554902497304556709988389149192374224017526770241588761829087830454585,135891462873206274092678157733727599885182674365805633954723370057536818909616439749743033465041957181,27098388713229707026021020586586431,69726994937097757645137457648065761257918928568239850418593155466742681697958114821111669592397295938,3654487257295893940274334904645,29856905399157844589162622336020806,402582038136814802204471625,826535536858546851453341487224800926260135651151087336190052512731494868236008287718508024512515749818701,8511596061657441118809288062228177177494524742979179489343098228043363245515980485274459151905117,571203542524704830628966053052954716224871862831020854629115263388027239653411725828856559316066940072304,1350323518509736711821989863950196208480631,126832664931676404458153151878042556305297564119003780100269787196399468823184235502350712,29938936276057447385418350557278586,106067228877151385419309299435674035805658289848732960367653244,1503459383199782408070571071197999125412288972089579956749571921410695948180668447446072930712,100895451276678082452800474513862581057254530742681572749672953222795715641286311941549072569870692777,609280296867299841534203466601621744959233462123711958844519556108472591895934253598434816775091961049524,454392716773025446229192222594951761439998428258024778024512646002567162069059470268812379374000829421551161488552387,9048176972784568508932513382222624172086882228157739545044,69726994937097757645137457648065761262855844023805274241340661122291709902060067520414264917676372437,8511596061657441118791193560554902497304556709993504494234911511623185079171684133217387518472662,826535536858546851453341338987404004388145107408153945166912750705195572403228710392176966207298663985628,6770979117945215794858191813154904800764174953312034616960381378376072963120559772608711563266092735767097834,480079208074740383482156797632693876473731880337357990008667035849912856244875706155325163767189680163995057155693147505747350567182809658678783191119716259447380750847]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 526457427401668470045965085390833978353178493692278943554076780947583405125072895699172370500783383767035140601540019902103168300469431718344267683349224405066188343026158599775141529086761169656253557109270432502732762715209921940113571111642348298395697143080215649944023793961154989954307925440095160259711296548490225581981708952716263233508121079116054244235253855066347537710073905761456813731955909459487559649038382460696754153003784009365490909808352009852857846054104164393804680127309904291121148665968601330858949896187983643272138795554022930856785533142144348141105056031918694613969056306591153393005077185645193944675780149542453171372188130383589204390883239250648872943856072921195003791380972224976454081580879705035007404819836337595337624451968989148498478983270836766528437348915713394079355397782233229072311697411005679438268443436529010112949929794463953941989971918872823588320694511193721633386936001469817372175704581902237816664732679604695738001335219687786902263268923709773737895322349940440758045020653508658772717662088519075837527887752267944474050204423694832705249768793196327470546308882667854662645916703627882330985419161298686910018697994273622095144198675599057111429448209604897695180096542651125324283769400090457903784233471203782144478937077773980686166626160711088968634309942247907500654700465621516249490871492429461423642669975683593113200230053558536554018818877725222350164250104965868735631438409092902217509591519122737666320883065561016895404041041849140582112109956608354794478973638997005468344779529856864162250842842480767097907859219354248969638832023965976398131755674868473452928689558944226030053783929265247640563656054896809985480149882801737069325082448330198278233341016037283136807122799560469299386585661411095394094566791364793357469835279116603628845888309700676830620404304712463299994416250935865438806213947740603552304807707092654098117711079723393794276680511621925260756587321102111151985999104509810047319138594079777033111849335595536886837427619404780314674816692195554332424701404928437766265755019114052614573629715392934201472037688667359121714866620960882642069392562264951232359906538754740004251865859319941872687657202720085432432144404612454311892899088729566660359865630715449470090675469258903741972060945758182313399802615398904743196961959379813625018026417010867561973020714756692858834460572477936092997850593767134197517733794336642090745453570764795996866371576477865664179096348450515089466114326136132289902307101046735462762591021711505401838610291732554444068467535664871317217387948424745583869105003129612946913982108272194441199115443361906542277244304136674509531174580092048321228786889311222060982392179165396994890121692284855339375940375482622296876669624158409214770300179803184605013240590327856432921720102456105265772956391337524872621346390194879873487279447309042067017962166626557985942470247182507913026929079946538131796301823494519659513140745876590205501732789525181398769514789499758223186088636430386938335471853620749698556563108636541720862401640891903625892955857608924022702836)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1503459383199782408070571071197999125412288972089579956749571921410720127287608756365451965241,2814880214273617551934059797851010779919163,103857002795636975821479056282582859769113880260137140470756157,1503459383199782408070571071197999125412288972089579956749571921489962796911708469509092389770,183527756738254688485177132714599502613804806163278803314156728687829095236898001959105451,126832664931673684948993990485790990113220187872328226159291963597072580970626262054843318,11782342508192389944037143756861495481896549630902463047067848952524245501448805554928247524930492,1110983119115127993156844321552252050365926393722063497124341741225608275321971448221152326987811335025600,114988363820762837419644591706250261445,114988363820762837567218544295926674377,69726994937104720170706610558147278417846647382201691023909890205255508652328281583666056086253843411,14036408005470609760508173267088343,38332820851612460807733305967881196677751705775997789611850406087161137104821258072583144473397946279466119574513,14036408005470609760543359786660853,1841269312789765381320874796594680585169774445422405185853405271276867720995012639171071316539157425505207904744134210052376955565055]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 112977866944008500810995506843591510430042004833050562781254697337130968204494927519575353896348027880045841597266915309530013695730185473509130737467527199286751009794417977741198045397491129412871105612530253696777785816766839353847150836075448967026812466081108953554381767666656719806415750965397876356003259978166501766353756689577764867149877119034172904538079818982002609175014764218038158918185402701141244400918476499274642804928008761685064185537887369874242695726878956422003041290602632333178110324721675543621561328565994850722943909026658175297651670602434600907044348646192917154453435860495385492838608081325896058755714752170947826911631519126006622008189557090904741226674926570469106338120534959356068678722370649891187324081857130119092078686710985670956237579615301860027279813581224502928811214984216840824005159670897806654435193483119362594326560478470453877648256004846165182808046447384629711566109659572458258120775282775110402499980791656105845591255800936013740978991875695373184766286803135150742725624785081040182605883602156286336265823163643184362198990770599719210991045087783631677963400278691200089868602043577741430807723135085911000997715758082037475797134781410929604607866147492275198435255774910349010182455358084556532526717291175409020286217463361397369105397390752849686073770324662455981459763088277602858058869488834670817003366095630746337143127520164014633905658114645823013791471685089716254881183152753560360281068860967057933110849760902850154344999379248927426725918302126656968334508799367973493753355332564709121081659948582841556873254804866057731715974743135649268888911242275083510205022381558355767692498121889632836285919656750171183271840480662522761169795372788310912979526749720375868770888225050827698259453934154803522352644223600559694045502628412298988931355077261317639450417599501109734150282747238106067134110783931169706900285162943237679275524661665529143545677602638103144581535035176795280571195835954096708122330095557292459231077791109028768733092079839917863821916747421401314352928071992277215956388899149062092049541090408602935056548193226813050841880698553411284304192224775259527954568786568393677839912390649976270195168321660274559886357247423290368203561406244377489162002063379298183659708838728190579385534728054056150181217578841487614583695909908427931830886528528033969925195446323245758214932489775523887037944916529287724491672037885903749162345690002364778991043442641600402471569412437324077517043957896757178140549800989935422800235047716037142164093891471185834674227157816628764407294446505405167771824624287720947359099763052396473043629678889248610412241264913188485447420498449065645938397638019203554210175950996683586507685331544161789418581848955657408615156623631853964203376615423039481319140)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [109371047835212253477500125519765399834127567263635133491323358940893945578643699092959931316725462053,17201464199093058415306137727841320,1916619174420085111191224230657896613327913,21073691125899001374381680297633775987574178477697126361498429249982424175397698485671201189322268330896794010034236964320303,3089120287396828931014140638405681805417703928310163517025703358840895132422788565380155065028925658028515033894880719991166833112113,895967623866058780487681257991233889234077951187320350976621947156827216483462097678671804500590060483635,36031585378525527853966719832669958564614937041890067964968002008627211719255355128387189513004672732210009749949406974686260,69726994937097757645137457648065761262855844023805274241340661122291709902056440152497481084861264949,571203542524704830628966053052954716224871862831020854629115263388027239653659318674482985194616757793847,571203542524704830628966053052954716224871862831020854629115263388027239653639511633854419110218371806264,4714346501600092768025738392633,571203542524704830628966053052954716265315074243012806585062695913813687842273858575542656201974901486650,571203542524704830628966053052954716224871862831020854629115263371691027342053980312046585252005921535035,8511596061657441118791193560554902497304556709988389149192374224098577178075238991941689057326140,8511596061657441118791193560554902497304556709988389149192374223774058624416812355234923630670909,8511596061657441118791193560554902497304556709993504494234911511623244513592344305171448889193534,69726994937097757645137457648065761262855844023805274241340661122291547632878509066948216511298384959,1158017758700861874615842796511533757550148640998882079327824341845100367656011975026040624168382335398976,1200572908802240154616434199842334198834459905446340420490924134763412413208435032988277296540542870598721,1191613929833528937774204430720060421721973323457401822351324178359557245723714389206753786567456442135618,69726994937097757645137457648065761262855844023805274241340661122291709902056440152407389300836119619,1175935716638284308300302334756081311775121804976759275607024254652810702625453262589087644114555192325189,9853441257835871918710715532270818453813912188593616714144354444987568562420451631130595942872475704706053190,146827716497121332864623003188830889051828802605416873184229044316198372088786099370157122866563363911,144640465772338320940250500961713267686475633174523660747803273709788419089586723446933609689540310088,143546840409946814978064249848154457003799048459077054529590388406583442589987035485321853101028783177,145734091134729826902436752075272078369152217889970266966016159012993395589186411408545366278051837002,141359589685163803053691747621036835638445879028183842093164617800173489590787659562098339924005729355,571203542524704830628966053052954716224871862830971817765694060413973150183612857208099657521180455318604,660021936610459135438792743994720478757934926299556401778501884732192846789421957163066984752535523330510164511011917,2743954517935756754431923512676644167371747520829271204804109670187713903701486675415299671438171358311637820096437662798,571203542524704830628966053052954716265315074243012806585062695913811693675751724022992290666029267399759,145734091134729826902436752075272078369152217889970266966016159031602912118061998064953743369169908816,145734091134729826902436752075272078369152217889970266966016159012993395589186411408671475865053410385,1039013191120293105321190620184924621252997645262254534813522244103139536435777746631487763538,126832664931676404458153151878042556305297564118927555519228789551281381569740726541071444,1191613929833528937774204430720060421721973323457401837317100855419576485285413064008284058880628737815637,11062503686205093260427672151650747020260324438,8511596061657441118791193560554902497907207522437167265788654922154660598921771020961258689115223,69726994937097757645137457648065761262855844023805274241340661122291223114324850640221433355277808728,69726994937097757645137457648065761262855844023805274241340661122291709902060067520414264917676373081,144640465772338320940250500961713267686475633174523660747803273709788419089586723447059719276541883482,126832664931676404458153151878042556305297564118927555519228789551281381479664335947150427,1039013191120293105321190620184924621252997645262254534813522244113040638307873527843015210076,4679299420362381972512489906609805035314150300310919372099578722649045923621513689923278350875954480481940573,1039013191120293105321190620184924621252997645262700560619821851648544000339169824537344848990,1039013191120293105321190620184924621252997645262254534813522244083330077365024401245436228703,6459235767609439344791734357145283196849224658658805571895913036402114468331959252205955053680042134655317088,8511596061657441118791193560554902497304556709993504494234911511623185079171684133217387518473313,69726994937097757645137457648065761262855844023805274241340661122291466513143614774549562921486234722,80118163883001361451738474607584474494635393916438378235246879487737092245613197245819097783029850330256313005155,143546840409946814978064249848154457003799048459077061106749305958060593670318895103481018779449799780,8511596061657441118791193560554902497304556709988389149192374223692928986002205673539134625526885,1193853674575706741984761873000628866175344495720243129659397594447986666047769747513652041954544534533222,38332820851608633118822317314947522849293519260145405589776277122747403752831273127270959924816525009039525000295,69726994937097757645137457648065761257918928568224883910183929645145745903185437569540636666757231720,38332820851608633118822317314947522849293519260150342706270746565929107835323650263029779615035476301133962654825,145734091134729826902436752075272078369152217889970266966016159012993395589186412441707158391297782890,42724575324255069378583219796031193863711717997249305060144942323085920842498732380708023968019386106234915029757348542526571,126832664931676404458153151878042556305297564118927555519228789571833710961129367802066028,1039013191120293105321190620184924621252997645262254534813522244172471432190676729800886957165,9780049302124189630339169263621151670272777985676381609866071037495986194585257992601716086089831429347325038,788480928663261638768522260393711327740383869465186227038075098808080991907579821602695033521340858610799,571203542524704830628966053052954716224871862831020854629115263388028569206203367809725464911430369260656,69726994937097757645137457648065761257918928568230870952533410732102236465499694283768156737855665265,1039013191120293105321190620184924621252997645262254534813522244152654719565095788423812330610,126832664931676404458153151878042556305297564118927555519228789551281381479648942515926131,1193853674575706741984761873000628866175344495720243129659397594458895640371475447829042508422336693253236,69726994937097757645137457648065761262855844023805274241340661122291466503241303386086135351467947125,17756431249283685353013939123154586877256234339734938538540416256166568443919049888790284618282102,1175935716638284308300302334756081311775121804976759230706404461979180721101722600585054171837057126741111,141359589685163803053691747621036835638445879028183843189424770083497866957740147969310762403876680824,38332820851608633118822317314947522849293519260145405589457503079720473836443553930736666504210939644270442820729,69726994937097757645137457648065761262855844023805274241340661122291223035094269683841912159583974522,4679299420362381972512489906609805035314150300310718455747319088641491006668110836704876841339627844663358587,9780049302124189630339169263621151670272777985676381609866071037362192615088515084452904765896833977060275324,69726994937097757645137457648065761262855844023805274241340661122291223044997789998088925561758004349,571203542524704830628966053052954716224871862831388692475058460063994594373389331655444566657743930373246,200602162134785855818984475857304608685577465377919,1503459383199782408070571071197999125412288972089579880524990880492312843121086475697259656320,1356792792903699409859242981632523897816583247745632470479188767861493982968725100526276031617,1039013191120293105321190620184924621252997645262878966581410340141457952783642837715509163139,8511596061657258615620884644152991961167831502271239482157322612043341486669241909104421122454661,1039013191120293105321190620184924621252997645262878966581410259011819538176961141926504019078,6477411295098486641372006738556249433138872412155769690990265910078189533995748651574032982272394446734734479,1039013191120293105321190620184924621252997645262878993805330301016152442301170619034363868304,8511596061657258615620884644152991961167831502271239482157311312875180853754149892532141463549073,4679299420362381972512489906609805035314150300311722841121712237897742935440394955528043605274642307784750226,314022468416377922510694113878355541906522746106050614531310604360046518620729115096927188562686719155936174410937511,2933756012899132089221180304534746628237633111811583615092924969275967205863110640367062094323008242821612453325539477126200172852420,8511596061657258615620884644152991961167831502272701073106527324954699900386144639636863438665014,199442100303367861034149395923500018305225849874872314420522130372711593566386351637640574,60277676143728018342528142526575962548599373974133821950020098396994702744123152750529214304876708154618635466128,4679299420362381972512489906609805035314150300311722841121712237986945916234517448094186478365235754345543057,69726994937104720352950383065689096623813707121309824728045363151502909865669214269337845525848896929,7358114763638674114078143005399575503163856500118398785476143674337602330540227750141412969925914999274976748,493794722969419926261990625067604926399667153759650031147609942954858981854612541391038471981716048108542009387628031]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13441964376734746634408174450637247340631333874739337447999919509627574080365626319545385749072668438128719544738523293250933789581324554596937414318671237876533400523543311714948712247825540709174550082628824639827191446899584048540034716640636830189986999734782051624468726437129923211501114137153359380806855068735132566512594124536314895598997389350741072328900144251687952777199280341455500060574528669401018511501208712928873197658576874073809822037234403314551165987802059341703612545826804428212365707350517782879313172210259858613631099979864437662499463901193358503742372700852664191935691882996393551098168239705397505559980896797108275707029470345870815870673413702941956365690299669209264641027126509583881108547418987564156397330321903232984618576059213774129406870452892931310775503415273116461539421950014477040933806821806652500997368178176104812441990780908139389247596018934998345397405507221135437850351785798203996637821234108845870525234563405318296764052038668036381507805339324684406268566355205789841831961400908463512571414894743448535150135757494011191465955948699821624991516842023923337318656444368090153284094663086618910001745268995123472092284126958560303375089524048962863178348978508874992070214478444310594482276813806760086291106395908548620078527269758424397054825201281591559056338908610080970731780745324278682209635686177794862115856653654527877997362965807627333138559316483179949043016389260688337854597662196042149048182658131649516071872430958799604043614106375035910791452607484860300381110703254014432971375375969202870152366851231452736655390773112044064714639853725886503934172732745197228033659461194845516100789954533744654225791104824024710853820438077611674131679339240235219434609584106013379408033793047008182479767421746466211420175717356006614855304202427793050806934038973129895800832786040204335417965074826280164163236804176788284232273485539424024951039346034571823502299289931698184346181125478568532415753129740471232052844455065893168878726126081070631144920296242337232876283465812409920431980318832206680653926342407022514637049392529610972397968509826799415036031681517583194888565285067734634710475775024303512927090115241297058311431187382908722482806800719186049339650593948320116278336159061334821225401029657188760258622587903182124391318693388773693604879706467009781642007049419604747932171409263983337368835149125198690259052724045198974063197571523846131925437659384582157700757645336541018368274162247250748795847391494834127982723167369854521408704322596826132131267412416446178063064619157587218071324260384273632029495658729026668608559285469000032650632458839620409291415790505227683394561281826271723152158907019021889453016058286300358268316621213970415290092599794988138447364044160141333013820944595823201384203493395147528168986953191409483150112590549682676648720401289006997839679417589253141797965769804878962202265155808884075009310732866125645228865482988395601257540263910826441266857181903686451119259465644532642866259925129876127063260613462020010918181277580256697555478750419675346320394435619900824255925888964921263993933395002445498771197945918369846317817712)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664931676404458153151878042556305297564119003780100269787166176323332818506134697489,571203542524704830628966053052954716224871862831020854629115263426140858915346368175559872847318549116478,43244315818292582022937685602613085,199442100303367861034149381113959002414371470480149671404367585528088802864167581500159876,13384332785133072528111629952004960097303685460020191405055578824777669845288432426132126279251854,69726994937097757645137457648065761257918928568239850418593171799631679905111903126640922787131275151,1039013191120270827102158770059599791007499779050737287688062235245716887946581680877568374673,109644454175810130150290472566824633117111791288485407990215301732576562002004058661150287966723225579,1633829685685189517591751703125605480627933197873658242654225234739626910882672295281579636716,109644454175810130150290472566824633117111791288485407990482921577289384816546792697998658402949117946,394461090692177925210785443621266806519625260251364209225635744029051133802495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 903625060321566949298180274577784317678510405848041310520258303374164678107266067473931287326511695758397816408899484928056240233639574712031530453817095858790868607570977780733318577328647617596501565362497862436788307474379173528225200189201186265117410752246377625024677872198616753145060640536311035236653270833316498631225960521512296317560061243842832890051176465885045872914881896003979477285082411295235380085346252098463294312306607126428942796074865996799831701048790765676128412486387758947506286443167073726182751110911073019456625804258051134276997537288739743209860053881375948203798221851288687310801397241611294508183551976698026776166253417421749978733956530161772820646966401744838209405719850795706395059774029342084378781801606990426540643854851426973772800540348228990485002525203315360525492906099650032141424859258552149376066289599190544875239370847729951981864684293611018108424742940121600134596561600860275970883430342254130515527231040638322357993671642221691711870749691481394906640244857189620493294200262280007754562575004815684555971757132846774369753244671812128121998544786833077551521794280559940364629699147904156948417067092929844029741247100986012143675244080869292487863789068426517164402388985398868398913775948559108962184812083482179967928658245415231103128659800854290221722056606549110607141630333733147797374845854674507541866193057666490885957302785558655038084556426639207177671184390203242888141136051169866611096543130649045560293850623719569192166179133168730718128695544753000237707520442062358664785054822065888180848646216335525767674839395342523125421857325873972422893489956327175236308664994893095263229802755029536636522508479438092363015965593461541765176401961512276465658593232944686862394754854930767642132854530195288831713079269925982033361018068154523787499593959588385481934700257630700875472823741504161846163815406401411436478101482925161724164436651827043461501468787715568657234783988488346895023938063366512454550905116393715161382622411202082711641532132168305197895692960001767498764005794374312517282281898334958005077288972020855193729190838733831577224052932368220032956687526873706551575104509903899511967526850782922657693886716624039635181966037837256429235466809534795552269559383950976435317996792025782925554792997911118493853694470832773782098835152331796965529180481080633592472367828161861836708539224002204118041942178328736151634918953073623930851627658384840605140349255626425126196812762277392078118316985672511189392859460192068526229605898972394975824632525734232500628710583091736098505941008069869471402697288297333727330267247489962673321319746678095568931597439240788309007270984839374219233596936812405763251947832765274282273850510259391513173645827696482156112756039681417592442220021097350838004774964003862407282002695918790882350042697848144998702013)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24345959509688459598895186115148653503054126341405507930602190926278976198085231884658,3349190266029449781891957666854574560186299571599269283385267084809783560723242365072149739111893474183092346719941278084,38332820851608633118822317314947522849293519260160215532698363447821376768951618515515774463047167440608443873673,23594858167529844208449983543747379276386777483,8511596061657258615620884644152991961167831502271239482157311313524237772949401262006421346695579,1112348475743561079507029768652484674302554150729981863079880673797137823540206277734260914608,106067228877151385419309278831504256482633162117932760737069489,571203542524704830628966053052954716224871862831020854629115218786536842592165442757419887896564666055090,135784726042915170838260436892504701964161015686733413135113759025752957397125344599849404,3644646609242095424266218813886,9112358713291252363321588748494315927234500541538986055552317422247682320590309071210445285734879,817170876309245262013497584998829407832261191604255206,9112358713291252363321588748224686841078688394428761793809640393487824184845017518788768237205992,457033970968848807822300208736812390055088059572807148582616999098936923733451254312795602785475447149627292376220442610019578612567285603326493386361602081343710280191]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 958716286580237390983595095196360909307585604349727736087788579592581366287838938485872055916159144391134975204776921479830037629046030609730756173077113642548221605422164973189711103649761383180749819370432546889483313885913814452866745039545237261057008577423317983240864337512896183303051215865095191757631343571052644919141501066665150844169535769939313907476710956570157091168416744409754853249737932793676610903097025127623307455444764469414548477949275057518801637207199415538960565035659543596912567153258922666215665874510473265065964601903443357389773206383358318598960855370535501834283690212267195460723403754647209599640187471268987487085611256366390619096288208507476827707565680727653716024249593152459473626167968217107402755432086971599213270857500900915240805359432895332222803264432603226370158410162278646057720611801784010984700530631296121325155674868870996124176687478764153798012370708590638164335337725674109662020539514794277388406124518391855632215030494832403466066191118177405326176987978572260452552728767419089014588787693480723446775499390296322183121559706848177809346646984914257428165276136382907809239688564519465373463479056720529185107698584772356661969030484675563468596467088515358209774303764201878442287659576493163632424697206110917644529688350705922108621751204423896973508415201991793160826465077461852218653134102608218268547836254231185600133727061447789334553425621080817870598043860270519056121452741870290723075594378549190299560162006818555415886241868847894278914736445148001100945869746902919152702298946024484713754279590679017443286773463480954689182267841646587915977441859304365860792911621862231708474408402504399172995162567031257410441987565757749562506208054254803599226096060380696868031411333747759078869131657759355036900900613703697566020461066151191905293955792908466492670200283094189759138997442579853425546874963619250256796829717639560813834762689491498386736347096525017182502464573334207302649513323033199179390953991622792508062595679285424817320408947258791763133284139249241028418451462824953335938788571171624788743797911439915479185258870196724804129906206119254555303039883808716571669145416235769013163363342213070457319660889167878124719161898260945978857009904557833708631470405812292341651779164664363762983608919970514289946980242206789320558585150674868081488995157970649803038540439176094373344620651492783412090381182565099379082147482696285055583691005924829594339285232434518586073496926567252557266875614056553522492530898721883796035184777514925560592524543178698455911439547365143042321433354929115492637336503287223862756397565630297362775135527957660842588934973905121386687576990712897274811374887821689229693391706803294438671798073790411055755633994245599233479445288951589339575760960763153539886751629218079647587664533)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1039013191120270827102158770038207026509745056064219254016555436551725513734673074495768607440,1039013191120270827102158770038207026509745056429594663349281084992820185705104164368387521236,8511596061658291058709763557809879621721088710565532954640501469287286666652008659021916956375775,126832664931673684948993990483179568665740363110672400489726959879192154489715908765924129,69726994937104720352950396633859469292603171860600503074541659837571850636747228762667142333029530418,11748967710756125746277940574552721554936127870606853292081271841363827300365354467232828893543221,433471974672437470105877609297790238298851606588767638310261810292725723033662863173978260715551943369837443715021640,291097237868848163745310770260143754215215318723975774522460428826890128813982754152190424886227106836400622642493296192960707473,69726994937096262579166287004901310145886875666605993837832786837859053458794431047711149319772027794,49906512098198770808168196210486442962713816949504291331244307787477562681500183772846615480092919169710540569493,1039013191120293105324834984898845471629911031633804166327231291332520773699209001308535241646,3551002416516607755107349375367497632144096016728632669304970093256496248017997965971708296077243663476466252227413130175,314022468416377922509392423444050107181412509779205530634314288145361901784248048940255704784276147760648993177189313,4398208346085182607756729270616149340545902076859801188056074248456506605487044758785727469080895280854549786434763602883,571203542524704830631091002796490259107240808888785087968629624548167625025389581348430229622755795516356,69726994937097757645396848211993217689536202416927945625192795486536515671213948856406351060985297861,571203542524704830631091002796490259107240809290617678747992610320593082320417851766732577372273754880966,571203542524704830628966053052956151868995126681006552706282706035433343502891172022682556477610743937991,571203542524704830628966053052956151868995126681006552706282706035433343502891178068639892186056863366088,571203542524704830628966053052956151868995126681006552706282706046341653212598991970427856913885745494985,571203542524704830629148311660422710241761109096241851387364342329866739265635625429590830080887670029258,1039013191120293105321190620184927232674445125087016190639192377073745022552631596102677806027,8511596061657441118791193560554923890069054464712836633716263950716469542100804349805316213423052,571203542524704830631030479662761671804663611696799513793040762159526755470811826222942863339536829758413,4697656369090191160609592284707467718173154833596303984563698313195118620291567773838154834897210260500626382,571203542524704830631091002796489706940559954939950266142224156773420643221273333862378371767226767358927,8511596061657441118791193560554923890069054464712836633716265947154631455783394117766883439655888,4679299420362381972529897494908848202606516714645253696267173590211206078040914833924687440135516525720353745,314022468416377922509392423444050896435115948221222421534103863275805308592906121301483578024912410990699875393453010,571203542524704830628966053052956151868995126681006552706282706035449959015137391307854061861948333603795,8511596061657441118791193560554923890069054464712836633716265282540653375203117675979576277318612,571203542524761869131369641815694300448430825515029712964742255055508280451427296073200779745067140234197,8511596061657441118791193560554923890069054464712836633716263950959878264385990992878412675267542,8511596061657441118791193560554923890069054464712836633716265282540653375203117766071362718383063,2528899519987471961070203595063612006228029781484839298912541613348925822955576306919702997478143409194696879169655616955519407864792,126832664931676404458153151878042875082329727183473656083885788183159376951082336324271065,676029001627744392618781242576729570864195429731159643525608982967048947105218262675876280730304470636057200798317530,4679299420362381972529897494908843679257067150869077063640321126773975772848085611209909172947493904988617691,74556815046992924835375968097351802847949914918369714015430144946069236033715535760918059520068301534107302738908,1039013191120293105321190701068060051365083744699495920871117639722509165378598434751161416669,571203542524704830628966053052956151868995126681006552706282706035433343502891178068639892181657474677726,8511596061657441118822859656487148957559176897691356642068198472737478146548416191107281251843039,69726994937097757645396850927305939832426856676397437236881956066490812021644652476073413239640275936,8511596061657441118791193560554923890069054464712836633716263950959878264385990992878414285880289,571203542524704830631091002796490259107240809893121371619001594939153091612588426949795593621535648234466,8511596061657441118791193560554923890069054464712836633716263952988119224750420003371806743444451,571203542524704830630180354510322254507835502447530338861273466016958454408667862335365724268263316241380,571203542524761869131369641813883613423454466432509524017002115469689455947852688984978821213029511838693,69726994937097757645137457648065936507445694174927557703403645194573113579302354608306384653747600358,571203542524704830631030479662761671737260452412796667849337076296449271087243182331843471716393458711527,571203542524704830631091002796490259107240808888760568039975770326433891472955176401492329796800857881576,571203542524704830631091232529805992900145728248814785651903246717979896920299727249925370295632466656233,69726994937097757645396850927305939832426856455712090849145783203729966139781105046482095110065601514,2991152096371856379651057466349,1047163324500857524746439681863037909628065827468269968687123558069144724479062131025750637556,8511596061657441118821050405092825765434958192792324177805187705960911022538089980747203448257528,55317554208909682999097942590897834687400079048543050426498143565283381805620530305068194798399591652598472621055]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1873335341260847183721266495999970616405601981898304891769089817014845611717753129832448629663747882269672182939296502651440553782806802110079160156200268772878290130294244385772932712874233897662708289356816416074773608625150615354636906361760105548773275130127964295078842711573968354168067324913065588343820748263951283347701051346544790838078642331349921075539469429929684209893512531726607657769852463006729308940734948130661274528882349471888037280194899050752450288464347581267616618787799451299743916198857341264945579851000509640036164609647156043708832471469317173688283025631770435563810039481447117019584969953507123546102611564781374292105865769974185004083335485754023828021864745275105100039867200630837105064804175664298452388125756808602070455787322860570254776308806101518480583596401796561268074553103647776084600103836694578404898571707389092903920970274603267357065220396659439030755610657598886143981093549535960721191396310726931201427060637429458533397200956207239912537009199445231474262912424586698495772793786168037309425010385111566059314231624831671893876786400046158470459384339444133932127921955919012042054998961292381819943384029885462706727766742034624466173876661966719537557714006315921051948732915981486391513863145872512884896650066610743451474455622032299417181042637279574724699216049394591455988327800265419135531156082498631347650455257162192696778351345465860490407466688703871384574808512032804032203994688952172635478089378490482196728065945823070436139675985885646889049521215770618713854743380455154440135254797300554564426843458263952077970099099431708634032129009501093942546058352208736311625977828469121289345991422969162169599036737664529561768263204866162892147828736134903692639063524646375016161748611234694819318802470279396726188497606959727272714138511911428474825318636881817265960379982145631427157112798129384418398978930678294611567176325847540770637579577454757492426317250388076334030811562348617166733279152792294484269808273526879901006052901333485210966935043127478365879536807463718311985495736784534957918451763223559331618801379873373652054891565759638785779281363517750646632247596735930082365223815724034387174905325669227529271213113115334638998282969541627085029394593900691743360023278755486644480461800830073364599321815452858610011109354346907593661439080207701915631081958534828795731383652854822537774984405890020764181639172839244041085845677012844804978796184891435142715944788619277127000246896212007254293916361321989986811930948078431157063892542604549559022051190667874988225753033905178307184253180920428853693638894249075572018809786292988859629039977244806538804124958679966021982908159467008067433100349146097439022170079477594115328438997233200371137750484892202909529421432117925154334021576164328091583782517441616229948831383344294100898012925167082885112726797498413751507445529305947016797348874117380682437030564370070965160346148192572367772907159700843960444912765)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126832664931676404458598020617534847611073123978735860147367100992736400707064047484386320,77713256278240956226379646476472193366842229639366686642874388504413073740264061729910711152032746110596533042194,21073691125899001374285354867537170252022835446678611430675129753213812560441071039485122916581218845568930216640688580312086,571203542524704830628966053052954716224871862831339649621306975070462657109554149211636821634471092665369,69726994937097757645137457648065761257918928568239850418593171798302127361062767884161205973519809563,2024940593141410843435784008269406477945320350221323557220125086981683565172745545176188042268,2024940593141410846155293167430799934960241913031124106788407492446462350448648077202000297017,8511596061657441118821048196291342106203652618623948492208503743141070705883948358057814038527034,16588712600055274437452150418051726126346950734422758726634158373747762591865744637161977877216322,15482503043417529841083148422612616736486519057495578625521214253240839273186387409987,69726994937096262579166287004901310145886875666605993837832786837859459136701901465116976327457619012,74709341887910527972577393303297838908455283371306622545476735000253198137773598663586224617844518282980782881919,670519418897289238245679854748537657186713696167115904,247185130998707378349094732509065723578181562472922596598833554364122453130016462257372293,3288119874385482498208415923409,1039013191120293105323399421668586463980019293462701787323155196646627941991836446248554052869,2024940593141410846155293167430799934641473861064959463182341867359571324303242198188170526106,1039013191120293105321190620184924621252997645262878966581410096633676286085260935038798773660,9119521700719049034995254910015491284812216171509794281111317891373953528881194173975180769925837818395999662,44998507617969988992305855566260653649629608177475924070088123,15992293159815925516516503098699997838224124330723704857546572219608155271677008967352438421204819193823293785455325027642977823636962748,2024940593141410846155293167430799934641473861064959463182341867399214419780045118085135449574,126832664931676404458598020617534847611073123978735860147367130703297343556190645063368167,74707121772290449694681131208243398859007063865274564840586769441965128941820331852824267031728992758920621702655]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 95163882459845853543513065263043066099760391321217014183651514214514970757650350399260456544982642370619891745760527942492362321893565487715172199472697179694923175040399288164614272971808419195952384939386768803739917709609056017798936714400391370381213888865208139722582099665319008174611927352641449850164414611785360147351108832495710814619992035976122332512795043087436229516369604526819027218850811340774432019774475336175244439671591927005825048551345631341894622821472921311945206883658169557594989648320691740589267389022724766924190131569711329169316833139557816616436998436704785805510673671373149548351302187503913987561535731049436924195679472833737069016838987336536572122770617573100112353768281449069073731814778592943224204795676159589163343933152910022373869481385277631938458118430985844717995231752134922978136883707974590662670695447971146927264741696939835517709534340653574583228413908358033605402812845144201633019855490282432988829005109356939730886873760878506700593589182672922437721937250741847564900275377774565416636908067036352848156669100436687650776150800820584812066068634002301658442084618320692815577633683595131203731655727946878620671684886067588350847756628386568702829245505682191256319689338899260069330731021254192361868429740612151861826751234273919717444809422475680098451537138670235554949871412782179138968598339453776437982990653279421118759715012468204339357110548349186007820835446794198916824601358003561981186241465066075098966575529638060077124377479565796733606855681606053315261870383404418947810708670593520348874574723217008491030697650958472897666495254461144597494342287637505817738605900285725455107895597578595296698074576361262491953133611492396862801580976156604378625197161125858139397228976329056648913998601801878510421217623860384603025283977648216379273567757491688878637078242774134246126614452155507038048340070060185561282755928338126716492735836888670949109361315958459900452372607252207365165402587706528132472613306451194281618888119970295333036631299705074197509140822559253349333506992020878126984869262565194619349904640110909603620960823444022444082456330591094978155687774326652373613769497764116071486953920806745036950355727794513103896813173559072643667262910199678528568345794519759345925079849328713802810539635212456768138456907201665580300833576545465614575427187009227738883646064859230532059833425177504026250079475344538346841989585587157286105797077942658078993499490831937062121003550707870821812480605083672512673962992646380115537838679448404304126052417882982304180863030417287026787080421802318117829623724502654075882700822025406650451911771819923157853416990603004366283343019030728968760437908902154842498348667828744444377978063466748325938969142500992635628475019431275840438978031547562924735006038532227450073177043032928669050081318407853517797334389623398341281380)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1039013191120293105323399421668586463980019293462701787323155196646661792505333687597177880091,140914395382511031741242093691549925164,160190797707605215301508561628316057391,128983095350493317943826121997978807315475684507442,9991414494101725126907881071909871288051679030,571203542524761874602653928472320960989894996174700202523369111001307018391199975835621008639149138362167,573444380992454982623604609150837291247701576029793994111501679534883833556410605921335915182270493867832,573444380992454982623604609150837291166816795899010447724095514923881682762327259653703767293377078476601,69726994937104720899385325315556062040302071299033074437977231662929871107976115101563145290877353786,64636589534304980622736154116205775496697442048106347282576535824365204972313290146478167435961272023741200711483,69726994937104720656514657601483305784221829987379088882015072032762976169143899698666487131601485628,69726994937104720656514657601483184461168207420535679936939486390910189402799427954958265400300781373,573444380992454982623726055599376243986700230831690706883270195138381774659561805030464385282546176474942,69726994937104720899348269131245552147301032032277616164069491443266073435606254792165227455393677119,69726994937104720899385325315555859839056563111913408393209109833142468324410210181635957150451875648,4679299420362849252296032871088250936248085824008039697900345750792740477405331606398515342203825061558861633,69726994937104720656514657603029526155068669087984437623582810687005059584326903463293419478694608706,573444380992454982623726055599376243986728204409165167385986829614485249618146511540180156140223102828355,8511596061658291058709765214363805878412539858213218484255761725677024904227795892490013774036804,69726994937104720474389448956977853669944186869417993503019125829631238625817706519382885451360747333,70000534789118039871015837217178316006501880158001969721622528272685756067165312689316619439088713542,69726994937104720352950390303688417590227093677327813947147147567507216611619312237090325094205603655,9780049302124189630339169263621151670272777985676381732471707925918572650929180452774298860906227962256408395,69726994937104720352950395732215569190697141459638099878097987303396260163588402884820424262030573451,69726994937097757645337563568364972204142338277484229006676280087656210164662595151755632122729185182,571203542524704830630605387455528246297738887019529825393986720422269461816282719873575863820019828899785,30830530399284352993549892046995403,126832664931676404458153151878042875082329727183473656083885788207338483891391255703306189,69726994937104223029713979610211736578090601158940106950957616475605420076966513615126349835294326754,9491127817280881648425994727083160558784191481373949706057507276167555972695736246589240039920554828254861134252152844453195609280392950095974350821,9491127817280881648425994727083160558784191481373949706057507276167578204776869811298761365549676496333168962089208647441491185136522469416865218534,720747425630484456642899646022148115826327530648696934148481648965928330606539654306072663045469484866891162492949883526552009627450168186405464228524834815]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 39734303228923763462142478242614418519653821829284136715360179212914114762832258215412950800649476321870689049404312740017507680670570811070765382309998779557116899807148063846909944169591209078286453608517563255245436319347681788192754498919870451648481125903170620346018669341536950584173710093062441661740234794912270047284773447291724937438228359935674942678733820665388060072780263574214184431740305841216169689274090903310187383315971492556119624469222700242288969365961403496767669160008033315773443639345831283606013437268165432374852920763144565340241428223704524219705092795288542500651642106990332455564400325922109830099109068248640185449077484236123453411099954017070842128987092040457577346392619284838922547268192742741402141678406741301588248640631376180858182593563491468298134586171822414161698327788704723778634860137302759743948250791188566387577812024491814758130732033767401756462127505014642603428392663214623183633795557278600412317709875520125040511439321761773135771618191408434805933893558762562745850050189459008175249748260032554962130896703198213987076788537593771708145381036884382242576055202894657425316012561653720357163090519415618975265789832908921249270807661462816591786348378945416945699628716597993327257295164672422983005260493523378877221518015445643647818305879206589286584564767914849057313042086361757698144089090237140219166855211941602349282337288231091123682814582001042199218415164505916449762722157992837792114476542062840867268792880062016206350784912556090258231424042361604980442695573680647280380912706611845980736397455527175678806880500583675037143006281464481151898121636395845258111626715957449615760053666921928027230354410729861776008977397695130010356013728153417958457941705731819331242788545602978293313331533126720358327120031754801026604197880686797693302341911981790587640481485337191554509785609081337128992792910041561170373507075315690220226322309511147675319940411731650579132174432282710620517328819829336317587814722640899505097071291437309226924968827908585228522466430876093114346706267160241968287912842286874388136001183173772812831107707497549911906434167049608581864499392329803603331571672074244429685064748635603725898761684423573802016473364083019984249971573992845930442656127163815324258692727394767996765993837661360666454377798475835838072975169435532511275211127731032268121994530526700489910389459150509450747535816403015779230573803616038714147002924097626490225094983928830480657326807337856735627499653641554404787188081756382714278421244873338135901388850754532674866046298169183002934247829445840822225142843980021412658770667160857781636880082676100469037405314620651187510600930686418306040010341417699950535429681598491616490296483629735498400491054297426718060868155689115281650511342675302432805560150292624102342279061521432907120445401662321840454812111471453)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126832664931673684948993990483179568665740363199886283612195299846198310689439929153470599,126832664931676404458517140777533395691689122933474801255346179649903835608505391587115148,571203542524704830631091188066548351535296377658355103377728920602037802799958887635368427579089019322510,4679299420362849231924178466619879199551286793922808732539160250418745549058281700589974888224039261062676651,571203542524704830629391145267427576737322890321577614721185362124126220510440842032384405467334015303861,463023479319733329515086889372897948652649650244918502639924608118029070242971644916714892255822820365666133857124651,52914059408256527112533887853734159948588848363289723832856747035227678919627439213700393703474757875680741015884,21073691125899001374301038002113384870713115388327444785417960959557720110978558294579761183880670734061874865762413196722559,8511596061658291132819417970009492378251286285663055526439461176987444687411335349678312098218451,69726994937100741767059086676835095461943946218488170305164990941535412845201537903114548130156233172,568904797281296906088186564336711553682585278070635768915380452673355515865019007181530722807998546503950832744120794,3950200102900279236777383995129887369795497383144041237620890378729954063916581341,119640662023906835358479792495100477921,4679299420362381972522437889196312931190319845853981784180179748626215899172055444984905404604848198431916527,70000534789118039871045479992022610557739745542136420923303580376133557282116191328996441267997098482,69726994937097757645344991450737644838428181191480361009651368094895472328453654859590023694533116409,13387204181807660600281998263940094541381571177386905709960833294129693669349304190310720263918088010443194041179207340253839023970218869483894850047]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 214835037063042501014172589111359781147811026915309527739223936171948610219007282764258225887760205647935753008880603900875818827976496925511263788616009040526541387134812855014607891268019627880927997064863146735427678920438663032834802122624896530779334550816640979533374459028144531199290801204028847047510036404349253475185867839380467123428644144349635207827034083588413190104458564890135862387942165568298130662838891348729245990213326593990705166207267656696903228603043770409089571699925544415952929697942432285048181172141666619617764766530949506414733392938120252205796734213981530508534179466396668925088689569261151144791509498897943929126313280655019428686346780035692005787566371739421537185333973089993183953031506485336790660802378773032100555823845883098204354673333073901656707567368542815566458643997608546727397064073323915993898927350505429690795912232958632318525475826511456717148482373190644355950698547862295289419001721307612325608896474595424236627772472728733592360918149224890507464029810064517930742799241695922265290612678021462569410451134316115249371413358777820338539322869740913135647798691861034704137908239761029982935217046812495230843033224760209016114493862032476971044166213019252639906046479548518104464137289748733882037636304519065797133563786136444232402117053533089655881223492642419565585203972338665752626126919451091799666706716982683636337952335109176765187049566891497308300625463827968529753187683796720564994316221764709389058054711627499634842274945323595405556180284069281104922947767450741438078802361396997415263875873130765864961771033151606007351889101625033783035835817462512682992320816230707488564842001429987692867570381087287411667083912888762390571754146088643137796474945589279339590285023979958375738527149321687809547299863134920151815725366897816060620238148360621879380719419847526942725300427217905618206190477872523116808776387734429170825438903184952523893745568454406828478224594482524596044884301679263955232127299948178978052727717769377900902345517741775495141577980903841133398509964766085452933368053550615642265569026554434877218534860744387191795124361280898043455691132364143028381331545331848656161676316563769155634479602659468874996115695215471098341232362439136560085147613091649899205017240477714398944138600240156384208482125881648778629330100435187210228499065526145473759641611336855163713883187139510786908820293369762565593877882549836368138718701180010759791279399524657186266575322345404257467980121553916142359177011626169110082341901227419738011433262980599684491235417327888213142746676919072166863200253412399151529092264261105951463858136065516380514911813343598792007560469190190971756055287009436815452693156454496812625722404444524480980109359828505829331983815797998505252018939336005038666315990095272888223023673988743465055795165064264797085074732585857307308248759798726989604716)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2972556463600208998050877410066504711623552021346063158852744267191673009163331997320526563274355342783676530583295353345153062519299,1841225312573924431379325163898082443580511012328147345512940262166196779073572047971040887537685895746833055398407336512819627672217,126832664931676404458247541310861889293742452782604604948609808181499913491401771990500088,2572472061266912879321224744685871474849898223055348330396904041890014970405142498221415966008114261551768145123071869691,1952132100338757025762461731263805791717968495343180008515235985351491942984372249111547213193766360207641816147575664981406296163088,271180036954549598123215846230453175071,670519418897289239575313498725526563498999701473182505,257261171555364009620695979813718975871750839883701275741133383563797409889085347245182571498714878754430252052269237722272613166,6899587501879533075021011969043283889482165131642200092073137935530581957639248215716133538044748667436516148,3349169333112375948399351017956432803801552195440039375836355369183857733011297905594108234471362687222299916166219547448,70000534789118039870978781031321666610976475726653568831564212886957109623902259011238962478083851065,33103021987555305858137285286708028,36997244631459968714667685356684093,6092103527612154639668969263975395869471901483093785562896029280869449242587589902254773426344530526200775490,312758719854167029835877225739687951469830266243191866891534111800968889077637637618667255920500795554937257202418047571181290307,571203542524761869131369404671684303233205385010321924326415218419747612545742283388793921344111565194060,2572472061267224833214402545936539918814546507586458276020360437188229392369488038315530715218539957833457842035420676954,4337686864567520674248200211825128707516421656667825199998325539035948050230484517696357144210142841904550987358938448736,571203542524761869131369404671684303233205384005838521105580732305884034591605642684511230286093535527919,91604787089454494641358233355452361445921945322645085627007991,851172729022502696274407232903013727036814387236825432097981228918463497278259938427925780936692773012473,36997502144750133244726223460123643,172635677703381858538687847404206436705522407242732857907782544571627799903165972117433906166078819187441785679802528116531905535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2111772984926810116825502445715244993069436924908971333940115917122105872342594792250307835662648286183149456029112127580449167335557153126313656580979784786202605994242857541412080958467941616233660490243249859519779406133942483011010545143103485838540003852595632942939718245455287351818899415826989589353359230009228948164647036332473578843609459382040384702470415266230357880536560616645807440557912965729673511132494733651402870125394545524595888746882115432619766903698164020332893935622128450056441042779785252500199947289806481876261650164202296280757863188328786558319757732307591055414463153221411516197660274091333236656240939208353405352104102521573414893273052314201561502585424516587523310542167531287352971961396654764451673696645314511438553864797891161909474377409184624158529676232085934715068310143859727969363701814716578408022589666134664771945157833125206234060812789524995468657733721671447946517629600781539784742701187673643580700866856883859415149427385393729910542067566121406549192468329525297397833897925526083057286033353572434961168459653258900686447527871698837324639619625586213720381057576809616388791745504026692612837342935769606762587380948764648240503793359738522713956212183071034769950976924200557356218584110263954455247693842688174310629133881206494234556227480499987979512467263678486668840279911699528261196161314140764993243761882306486313199718131884911063169733875150984954431676394164399920308442603159263827145826845906022756686035380334111372049162882101304081891759550899357039128304675478487834419008230816760497700027337077342386493199034744145021286019710141100086932750819137943367745975174127101517722223542437210988619505034664122593266849449186979661623293851992521111512354044619726503217504099648814741436862250860171157137184542945789296404782129998700329749758632537283565174086909778068912563581002341636307584633355733515345032253147256951173420946320024891624622486212266023079255819317466912113263643830079871748979525592784077098460157861146408208923674447941998216371508064037772378129311944207269246015012775091762629523761670251909199555725573845356098727400788806115319038968128449428846519877402311570193417028488528237383021807581816310647223364295033143936929359720514010961890638742398090756884736183914268166142007145001490905518537804506436559556255329836442061317853141173054671666045759168491425478619505103616270372041085726913943510134519512040146201718249666277471785765737234857219916755682101534403386614963036853775284886566441199119299407163198280558287890733191109200294154886350721857179598634309127844752972232976985984546976147428627604264572871034052387815325458221933938470343543668282916958948428425007233079074921904247594828474869949159411005110928244935004819257738684371960665890641908722990310723347542678914001846503321558346953)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [249914984625687902164655582357793063961,69726994937104720352950366781211462797022141602275210095896085486558109691358110679261611594226975816,8511596061658291058709761348940979641580096538231462416478752032903179168932599934589515035952208,69726994937104720352950364969972338542967389840284904444010802897887445543573941142723022414944519401,1365000155310060984683654293275705816769960359106069738,1039013191120293105323399421658713034705421563231369312867419588850849783815373247866707494123,38179533105241694505193165685458268284002471831357510444396584602702929015919894764572594428817996982001962908863130947929599]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 122141184878799896558238329744103525875364600171255901216080114769686355892815453975621949543295238444501070204429706587877888465852653228814914389613097840363234502422225639646994225725012676639203401053936597173014396382713674043136624385591418293669479581630002756379317657368894865204233356351825441669626230636205709948711174346404651418406068610134381412520272921240006169534757262332964372284891256858793630478998017917201781653381056511362592292289976163959425381644305056880179234883904216398936724147200878344580137957188064486565007066392257345210969419529089880627214998421905515138555771282887442273081845947911809121069350990423247132795312503859426378575787538761389078114803951563358674441470317256323671699684933998898870411901006000441262846571693186727399647557273773732292802009535968169524503586377741938443629229704417063818766741298052087449553712954410667863322935504724478352535068850531245163702534021437114170281004519946063864109953097456189456832768357206639994459556836869886530403397736972785655270704493718935435455155491220967303452856789640821524093848033864553133796360868465002807134044863963402138792449576833432533011056962274500047094736091399941668017711246237408160071824471166841735618826577214169859606291484480403541129359079708505701826763249331050875246364527520405296222220495414576129242566142593497602538713276765383121628702839925689707591026074015937976031314437226550975595491365023078435192408444601443654904646631540290466584894813034089139261940225005533366106646325502548845989217260560408849675175583161155839146770016542585716834730863399315351998152740390909061718395316599451328369566852327443601176642568562862570642152775682998953233512399570298211838780842815226700026130808345241739424899017334686769144792674008174461235083905204847117615462135596058000828703818107920273250818646248443432302840327910243634747447150600308286937022721229970501531978000900379666486394025893712582971134385516785760605621994477367382848403769138720044421226651326437279737575526352184874859652430223383251657556028770447182965965164924030798218474195178313939555876924848797712189961227075583742818077637270065321557992822536805979043348068345260408034007163182697357594933186722450689050240117587574687588287075661317302991034525328188651973517610600091369715974129298124419282066213524158673638931029266241241945642353370448471390236799489753638897093350977508642714969450596489068173676636930794646816873704850651226584134152114439060718385101675918240464937695313405476582156039272867660771515440744262767872468639902849283246138411970354812812308050466912657005252852729196743797557207896016887356684620866846385707320355876523224757520144677826248896546243925841104873474759432987400207536887567616340)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [655115474249970696890623286345491402795761477616538589392657258532723734595077424125780144010555764213808523458496005,571203542524704830628966053052954716224871862831020854629114861958277453385060494831998697660149229798941,1039013191120396857752656414657419004186501947645618087709111018447376369216792075231333304149,8511596061658291058709763557782922968674327035103809447247535353369048716799779218597578400712579,571203542524704830628966053052956151869000063596462133099902196892998018707900746316302281448834595932044,571203542524761869131369686278045328386169615861418986304082991965419108542051188431038484722675433457658,1039013191120293105321190620184927232674445125087016190639192377073745022552541504317847357436,3551002416516607755107349375367497632144192361175184493037664750138694474229962564915815354888096028035275467764395001855]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 333700469927811151928604450087443433902633439047686109633648857818958439491892145914295222425767397765474384492723577383041967368482536835301866923144687160446627242550550936579516658543925218852314053996859516936870776827488408613112797545056535186139545312746466500821752524539346300905406860626623932310489838169090555402697578430499747120100458290939069192576193341480921237813398932089833699850587705159364404248439323493250818143425343486623659712301192633636017216404653463580113261229090249278801968175825381117676377626176341924993689550970412022220236647738991402298560981215710838509572872605701165717805191857854332852902079138017940094526009872746697686629014126153988244887654914702272847616112626544895170166726416535763491471344690998511778212579371957425589931467107571381964913914675943333940904971475896015393625379639758865273183212232326027932854364544410961446531193568880885779103700988067160653745179504789696491615577513459409221748592589563784768331681719279611106018126451163176257885126718390029202514331053775090244884730371427393778011428566177478800723526050264013037996139013896956135617442661837277974407424303598275444689586961714713818409243602850528308966469062503665565652471258756435592787473214073095929320385835379193745124407856762902279586241250478047496460655753347459981924664227688056734646239859452211610782379819483060122922198192935632348246070611127005441997267914444616714855335111711632774189394705618839779321648474150757744443530614181567059127280886069819966228164248783137950925733954350966159596292166886363985153697309087300463297552987644353972244674336944467181634218714728479826242448287491913675469038836490689886982192343277830675692097697160168289460798076831132404900760495383545483359437627331087645643013189554618129158534230346437940304054769633005353344183402253188832851679755538392038355246485160635915298925977831665560265929878329688124710623459672968522122851171990737395418054130176044758578809451106527404766555055801281056282525158490650552521442368279023547875279529098133802616504077748713140310335169905521921655441360684302321167916689853845149551002816797325919966804573377899865592275134874682314104495918831690834021168872328279513366767933001013993051150387103997142400333566700137219596233908639534765475069385778520994767923314035330128121289718662900929880696105388957702683319675817900277172503164537225996085591116118394228841721584424330081862522669921283830897171622140157184346004771094580921261236722516589643127170203278968993807769341663475013534621629716343733640341344269995732995568070610651978261500502222200883535157391350830365876037283258695246948992573617748392419754462309226401235196711247576914710272410346147828532240951308218807983850572276252529204599413278120)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126832664931676404458153151878042556305297564118998335582399052155596612617558114542143870,1350323518509776325905460605403437932530052,159517501897453104243448244094044129670,6991154985080262672220411054933813950264154958847751984086514512640890587813631114903168827469762636141414829,1039013191120293105323399421666940959422698087420546818149237990571633081015877547704220502454,15578128661938108499887153810426302,8511596061657441118808383436598413806813996083828739159998453947007617915417098286044633171610111]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 61562879925388911741591569088062800022119209678592650113644135011346698420838255780724027976767662153296306745650002672782339792566641640690988867357126000606834201142250152343736039402696882289915544045732357729611205829664354061455705563282931966387863329647122886012708408360542425742949731382886138335862438915540199073409696121857051346402508747709218752112534900646462456412948218084090529636001514945340517759862383698668718974109020759693238824014709376795173498608819965916372275828519983076899341817943109029128010949363681364836403513213905406295396743111610998284392142515219110497322009908776279973201507904761108796396951447039992662336221245518124023567270754805075166605590280845882455731345124254930193565122760197216654463221735398688437842480763324466447592018842474328536091650404984657877759046947667928852332545995317237127985672552459280049894691609105771813644137003161744771365282006068561256219209836615305086002890571508747919231783757619042866163597248791588745876394320226075761645947140665373699022591721705832202837447718341094776235322192273968753456834013404005590208954775441527882090306519675865693289804434672643554966899068296749601394888709070406303560370999754659974112821998381533821061397803178246230991516308093481809596441714646153407137406048495186978475907241679757578067320299140430060057673897389895451312558083457211384662475584605416027557119780927819970318275080850501534449766710074976031804869760853375852327900790680044139898964689226997070204822163563925785050148629024981111730274876038168729680364639323480402810147832476540134856543454351350546773476886984705546872906451725586574715537231780724336847282111783099170219874016126497451724051261176404433552002437329322560576535607789077181192723071152889123871994784064825084658165253811165093442074762296593245063968191950652909164938122623822418133344422179821677920727787622197974229565401155737132234501629432171772274067285122626244866743419226485176170108768423884288041677581416389311340425540768564909774875815285734627612418185085048990123142663515664953942147972469430735829428405369709631939159112007509846182078462750955467382787986842614782481985846371398345634857730015631192268664172547225245521809734177915789600701497175166214870151071812088722308942039596617155598587400907037076312840033982763039586156818883051353412192821981129657778271956993201616009976741452014401762478451304133593368362572048563492774588270965799009240864935369128646153419979164413066420931228527887414185040169201869388190273539148234993785509572704398894843344411930524396269082780444331669092301802773188479383035025420235692269167023120850448650358421132131177675344447640438604146169502640728473086905420681945084424020905814649470304747744324586823076516462440497485564016166183748015409183518116699790100296031814945888084007560417924745486491372712244053092186201384)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1889953984792178935679095266432204191465639533384554915416666738331874107462896168]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 41 s29 18944 (Replay.Compact.unpack 41 18944 13483170094167206845224941898427887667584361794855214737378564517596116634479180914192478094079006007103791845549938606158082692787700090832320221191580702310510664835773240655261999861461713438300269759408467192745985572265295805654600210400739141336)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211501180070737276895521222125767244903301929469655491280904 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))) 18984
  rw [show get s30 18984 = 61966860498547015211501180070737276895521222125767244903301929469655491280904 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211501180070737276895521222125767244903301929469655491280904)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211501180070737276895521222125767244903301929469655491280904 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211501180070737276895521222125767244903301929469655491280904 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b48,b49,b60,b61,b62,b65,b76,b77,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b48 b49 b60 b61 b62 b65 b76 b77 b86 b112 b113 b124 b125 b127

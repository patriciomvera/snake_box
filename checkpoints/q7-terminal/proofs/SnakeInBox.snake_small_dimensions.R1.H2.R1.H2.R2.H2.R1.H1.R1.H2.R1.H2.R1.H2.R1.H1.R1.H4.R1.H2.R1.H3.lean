import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 31338833059849) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 42334217707533))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79716807745545) (leaf 79720029102097)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801155093) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 48934106112023) (leaf 48929945346057)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 85214231748627) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 30239321546759))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 30239992635415) (leaf 65424633159703))) (.fork (.fork (leaf 100609005248535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 47834058006599))) (.fork (.fork (leaf 44535523123271) (leaf 44535120453641)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))) (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4243789)) (.fork (leaf 62129856716879) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4227409) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4342113) (leaf 4366867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 70926621089897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 70927023743087) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69826975227967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4571527) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4505999) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4538773) (leaf 118209782145159)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 102815008776219)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (.fork (leaf 127005338427527) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4473269))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4473271) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4456889) (.fork (leaf 4555193) (leaf 138001528610971)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 122609976598727))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 4424137)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 114912858317001)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4587987) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 135804653068487) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 123710025179297) (.fork (leaf 141302345474209) (leaf 141302345441441))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506087) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (leaf 4473321))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 141303956185273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 4588033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (.fork (leaf 1138707) (leaf 11275427880)) (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9663832080) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 8 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 10200743955) (leaf 1335315))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 13422362643)) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 19 0 (by decide)),(jointC h 8 0 25 0 (by decide))⟩,⟨(jointC h 8 0 26 0 (by decide)),⟨(jointC h 8 0 31 0 (by decide)),(jointC h 8 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 32 1 (by decide)),(jointC h 8 0 35 0 (by decide))⟩,⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331))) (.fork (.fork (leaf 16912449555) (leaf 123155503644696)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩,⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),(jointC h 11 0 47 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 15033983072)) (.fork (leaf 16107724912) (leaf 16644595832))) (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (leaf 131955757547606))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2433163))) (.fork (.fork (leaf 2629771) (leaf 3088523)) (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3580043)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 47 0 55 0 (by decide)),⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (leaf 4137099))) (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 24764350480) (leaf 25301221392))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31475236880) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236435) (.fork (leaf 2301971) (leaf 2433043)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 0 7 0 (by decide)),⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (leaf 2695187))) (.fork (.fork (leaf 2793491) (leaf 2809875)) (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403))))) (.fork (.fork (.fork (leaf 3285011) (leaf 3530771)) (.fork (leaf 3678227) (leaf 3743763))) (.fork (.fork (leaf 3776531) (leaf 3792915)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩,⟨(endpointC h 8 0 47 0 (by decide)),⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 22 1 (by decide))⟩,⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 38 1 (by decide))⟩,⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169747) (leaf 2302115)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3023011) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18858967080) (leaf 21543321640)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 61 1 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348628008) (leaf 23019716648)) (.fork (leaf 23690805288) (leaf 24764547112))) (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 29462167592))))) (.fork (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34159886388) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 23690919990) (leaf 25301532726))) (.fork (.fork (leaf 28925411382) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18859163712)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932905536) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 3088579) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322358344) (leaf 18859229256))))) (.fork (.fork (.fork (leaf 19932971080) (leaf 25301680200)) (.fork (leaf 28925558856) (.fork (leaf 33354743880) (leaf 34160050248)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 34160099406))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28925657172) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 34160148564))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 26912407638) (leaf 33354858582)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18859425888)) (.fork (leaf 19933167712) (leaf 21543780448))) (.fork (.fork (leaf 24765005920) (leaf 28791537760)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 31073239136))))) (.fork (.fork (.fork (leaf 31610110048) (leaf 33891811424)) (.fork (leaf 34160246880) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 23691395184)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 47 0 11 0 (by decide))⟩,⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 21 1 (by decide))⟩,⟨(endpointC h 47 0 22 1 (by decide)),⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 42 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩,⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18859622520))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28925952120) (leaf 30670782584)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 21442020302851) (leaf 22541666164743))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 31338833059849) (leaf 14844413698051)) (.fork (leaf 41233498071043) (leaf 42334217707533))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4210959) (.fork (leaf 79716807745545) (leaf 79720029102097)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46732801155093) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 48934106112023) (leaf 48929945346057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 85214231748627) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 30239321546759))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 30239992635415) (leaf 65424633159703))) (.fork (.fork (leaf 100609005248535) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 47834058006599))) (.fork (.fork (leaf 44535523123271) (leaf 44535120453641)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 817101480593356630685620125706) (leaf 4211019))) (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4243789)) (.fork (leaf 62129856716879) (leaf 53331750412365))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4227409) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701903) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4342113) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 70926621089897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 70927023743087) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 68727597867123) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528305913909)) (.fork (leaf 68727329169461) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 137997233135739) (leaf 137997098901619))) (.fork (.fork (leaf 137997098901611) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 70927023841403))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69826975227967)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 77524764762243))) (.fork (.fork (leaf 108311090339971) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4571527) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509498214958530568) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 4505999) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4538773) (leaf 118209782145159)) (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 102815008776219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (.fork (leaf 122606352326811) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 123705863954577)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (leaf 123708011454621))) (.fork (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833))))) (.fork (.fork (.fork (leaf 4424097) (leaf 4456865)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (.fork (leaf 127005338427527) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4473269))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223))))) (.fork (.fork (.fork (leaf 4473271) (leaf 106115288719541)) (.fork (leaf 136901614297269) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4424121)) (.fork (leaf 4456889) (.fork (leaf 4555193) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 106115691389089) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 141300197695649) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 114912724066501)) (.fork (leaf 121510330736837) (.fork (leaf 118211393167559) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 122609976598727))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 132506789224649) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234))) (.fork (.fork (leaf 4587987) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 135804653068487) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890977997))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178595087991454503742496538716) (.fork (leaf 1178586625400023222798062420060) (leaf 4424157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 123710025179297) (.fork (leaf 141302345474209) (leaf 141302345441441))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506087) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 141303956250857)) (.fork (leaf 4424169) (leaf 4473321))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407411798191)) (.fork (leaf 131407143362735) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4424181))) (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 141303956185273))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 4588033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000991215671) (leaf 9664815120))) (.fork (.fork (leaf 1138707) (leaf 11275427880)) (.fork (leaf 12214951990) (.fork (leaf 12886040640) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9663832080) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 10200743955) (leaf 1335315))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12885426195) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 13422362643)) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331))) (.fork (.fork (leaf 16912449555) (leaf 123155503644696)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12886237248)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 15033720928) (leaf 16107462768)) (.fork (leaf 16644333688) (.fork (leaf 16912769148) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 15033983072)) (.fork (leaf 16107724912) (leaf 16644595832))) (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 123159127523406) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 123159530176596) (leaf 131955623329876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 123159664394326) (leaf 131955757547606))) (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2433163))) (.fork (.fork (leaf 2629771) (leaf 3088523)) (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3580043)))))) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3940491)) (.fork (leaf 4071563) (leaf 4137099))) (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 24764350480) (leaf 25301221392))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31475236880) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236435) (.fork (leaf 2301971) (leaf 2433043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (leaf 2695187))) (.fork (.fork (leaf 2793491) (leaf 2809875)) (.fork (leaf 2891795) (.fork (leaf 3022867) (leaf 3088403))))) (.fork (.fork (.fork (leaf 3285011) (leaf 3530771)) (.fork (leaf 3678227) (leaf 3743763))) (.fork (.fork (leaf 3776531) (leaf 3792915)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979)))))) (.fork (.fork (.fork (.fork (leaf 4169747) (leaf 2302115)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3023011) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18858967080) (leaf 21543321640))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348628008) (leaf 23019716648)) (.fork (leaf 23690805288) (leaf 24764547112))) (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 26912030760) (.fork (leaf 29327949864) (leaf 29462167592))))) (.fork (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 32280739880) (leaf 33354481704))) (.fork (.fork (leaf 34159788072) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (leaf 24764645428) (leaf 25301516340)) (.fork (leaf 26912129076) (leaf 28925394996))) (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34159886388) (leaf 18322210870))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 23690919990) (leaf 25301532726))) (.fork (.fork (leaf 28925411382) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18859163712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19932905536) (leaf 23019913280)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 3088579) (leaf 3285187)))))) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322358344) (leaf 18859229256))))) (.fork (.fork (.fork (leaf 19932971080) (leaf 25301680200)) (.fork (leaf 28925558856) (.fork (leaf 33354743880) (leaf 34160050248)))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 25301729358) (leaf 25570164814)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 34160099406))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 28925657172) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 34160148564))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 26912407638) (leaf 33354858582)))))) (.fork (.fork (.fork (.fork (leaf 34160164950) (leaf 18859425888)) (.fork (leaf 19933167712) (leaf 21543780448))) (.fork (.fork (leaf 24765005920) (leaf 28791537760)) (.fork (leaf 28925755488) (.fork (leaf 29328408672) (leaf 31073239136))))) (.fork (.fork (.fork (leaf 31610110048) (leaf 33891811424)) (.fork (leaf 34160246880) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 23691395184))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18859622520))))) (.fork (.fork (.fork (leaf 19933364344) (leaf 20738670712)) (.fork (leaf 21543977080) (leaf 22349283448))) (.fork (.fork (leaf 23691460728) (leaf 24765202552)) (.fork (leaf 26912686200) (.fork (leaf 28925952120) (leaf 30670782584)))))) (.fork (.fork (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,29856945013238511299420266272559108,36348583872420101510567642270797833,337644439144631823594504201035474407436,26611551472501694385986224773140494,186104251986542214890497141950568992783,305741587804228498985678562294759821328,186104251986539797038821883895200616465,43974660955555465882030788471492626,204715715923834479875035254791665913877,26611551468874179003327384360587286,22717804197570936019325552790081561,38944762041267400733681391961640988,252573765106100831984798803976665862175,4536095224758256227553485590560,36348583891762914624401709066096675,329669314529127012267222960764056244261,249914984625695158228618696732784168998,38944762046103104174287087970193451,22717804196366732980586534314741807,233962301564917945434038904101108486193,204715716399240931661029344854877540403,186104251986542214742670987781759832116,4753999269073820604872522731573,180786691055414826934773596026428461110,22717804196366732980586532435136568,3169205089899514502266808700985,334986226631124635566015735788138663994,140940972091,145237708860,110339657790,297766625527204496884829708158133866559,337644439194149424428049649083057311810,41216362200273177183272971102195781,337644682622678749505226878858565652552,2765985238665621959419466316736701247262794,147387617355,42269670743487100654289191162679373,149531234382,146314006607,139865002064,136650199122,20122051957483014270628282619662420,212692057483959033993285391561339703381,212692057414605377573633345066795798614,310722272073888647323062361,310729355623630548272943196,133428187230,140938743903,262366567959297537872760929,129667797091,334985983202574757716887362800646361188,3288099320137791868688260272232,30506011848043778176203174583111786,3268289863133344097525284802667,304677643984648196863725677,28337441763843861024879,47375869029293145198705,28558900489821458316007685877665907,37929982867170267762808,212692057929625910616795628322530791546,329668097554835392535778668967513034875,233962301564951795799709967101868380285,39674790119581311752153971198857343,3169281252668872079474821173376,25962752021863400093065534578921605,212692057335377215059369014069516308615,36348613611995264012430942070116491,265862232723678548598829126245079847053,196739374353883778023159022993400926350,1611688954707015909566456712245478370316431,212692057483930019773614647058216292496,265862476172014914599720371987679809681,43162096766047774152942870219264146,180786690857339584946068513693184037011,2228486730204495456885572997270,244597423595527731132124822060070867095,24989711405599679323150328854581400,1687966048854480099623108216665793750470812,204715716399240931660975290657521897629,285803329997958015855437189731939979431,766340220760227519070050025802138394500432847611990189,119644556286174483091781704285918695602,30830530399284353119650688324735155,2376999633872701353405465596085,19472826683277828616282529069633719,12332903453238093325509526112276668,41216362200273177273388948142854335,680645157003954880430770653392777815101636,1782706200384914396352170004697,5885348647600567178528862163344982575171296737706725445867,32778473683436808865907523606647023,33265310942300775141890164678824176,32778473654422589195156423413698801,32778156741772532137806049237897458,31317961906845500442008207579779315,37808808416700183469757949964554484,1782712243390789063004150403318,3723878398533908730527130325241,93547390294867470879470130065559219363692431905024,18256317964718334359069113681285383,186104251986515615127724256599308767496,12332348817410587566824342495006990,36750328190870162608399,265862476172014914599720371986606067986,40891873363221060489605483593371923,11285157199994714334992900443367684499992318252,16877015066798867961951534610649391,337644439194159098196006006725696950577,285803329829594543882776625237187825970,47811433925944405071933343069021678300072219447679396413018464,1505481382111040180887931162983,13631284735034704805024982894743917,124961631004007108581960578077083406708,3410770618190071538015364611872230825956526511829579715111442444292488,35156012168729268373046558116210929554406846089406419178721674,329669314529127012267078777397937967511,1505441481507866366797620023738,319035490681676628510171989515533554150,6106001066721700481597149345406336357777685634548219613674,297767842154862020708585894520412967404,12332566748052304018251046187012595,51428123426333876577585451633706049229277116359449968493302264,1802583359596551916773294838268,89994808157986524073695528752656568622766430355341859902034431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 918222807684500539953593580536018067138759544428455227451892411443271326163149272580205984709558629191500352212854072261218214417518571322747832906695248746305799291699183700755143064664417323630594802818087825759757987702040262366805809274493857475778896361228118234722736297143152440280636421484062261533605461579493538814218473453499362579150582085978348373497643038691556496829105730588203172267516288180013909718308714376609047647802928891362319607164825293357664938000950070075273956394510612483810711010423386822061673092041638108961650991172015735959654039773566777934989260248755406526095971092499402122382109505177975487215852901997642909842644665188445430703845239641582164242636627242765737417323153692581709719920782251808973927722687005513576770819401085960154851612051947732089741795435388546290748553018005060006567294156713232729549896105520154911105657179537474750109654153949327722561409396202489552437075094247899362452857365558485755357086118568180315054083871829526306637480516763881454783387716118438792737120412604123963178257999335440008037719856117315547297885356379132495013079735566817882213973611523860858057392286200005828052371763149769855245956668575823338990835350597915030418471117124305786229026484786138234149110421844555657094391004431597698252032242730162054805852375693984198137367921818018743189420580343030531974807668370546219393764656959431538986830237694672877134058944906889194350172846906683873522430068339475403529287496397921832744615061569255163964330619100596295941704367458172251747465458318351339946325991852214392532725816880091630246007633090481881620543622705161338300957562492547624583173773179662661856876152490766354580689930926334605418689627592800160384861468216050345914469803592159559326483377502702655328989625315239489648697492907282250749962066721616962849825192847716239111151745721963114255924516205122447424895723824593186995128508674324885765710192471736016201801321724414317283862412310359569104114022745723377593163660705724121424725981092705302285949730901076485258952091919934585492349445920722034160247191171578913677704391894432456133662040482835244188377426304673087813333909710835683935872318834643769013503343420341229724185876782886330349916222200512983303131825436135038788570220140647242972949893962325554919133000734649772607589227447928477916446878682710152943527917852569590437532792830279421473545837168962548705725132152775190785260846698257144957894267150135274952176027714878660711298279158000060929043288136538448329596718440481562881297808673576477774897907114657901850327503273512544565669242270553369851673146148191269457446138141467750151414728205808246206087302563554202956515511231859642443226491386581341493610184820185992158586817648267443844236373865018716582145831051013881700368242678592708142147216124662899459755682844979027526739573561217804690750568590655247170501653629335339371399247206139746259516161888707760571194278790412862850338986906935831339787998331769651120519127741560918490033669871434089803345054238160452531769909584017281729661872505000065958163814510453764221150394201103045255101833754415377561904075390147845362023915916371947417813015968890057508776565021080207980732442320388445302325008853000950088167520758330494371848560731819059149830274734273199006384974690423430843046)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3235481598109763005526553807911777895788253107950353715358107661603339,6155247451748783429617793649386227055039558905597607907855,212690516010896621932307325074059301405,25962722349988821341376621411570222,27720770130069016111222582098280348480289150604700934504468925638743528014,5934523216631897545218722287661325828012691576040091914832,138792768081,244597423605431250413191978365706736211,265862395022569459364472591800288678484,32454242362093741088905258800255577,14605048363887233698891799113863772,227080377210882603154325879408749029962462281621071631463268907993593802756707,165503896270876055057247305765144859237,2911758290802637286683556647526,622645742610743394024053130260827859879609455776109167,3033349464194840526133315177634202548267909915422612892797275761382020,45200061524308929431303968180399320524675871800106226664706696,4575694797429831507103958143627,319032975336058724851748547628803035788,22717804197572706780649241734025873,1505441482835941850517021495957,27720446665017088619015264666953702319527172970562638315886589507551728302,41216362196644038415075866221908668,225985959678009861941595997354538439358,19472380995848433136927741145879232,25962752089568706389893164498195138,4912455596463784758257670165188,38944762041267400895810977473237701,148459852486,27719772608750317767862045826263309327572296218672040387580721059931984583,3383761304779091524397222390901282876170609632054377979603574788821704,25962682735907564155164629111149258,37321971159045143031472553543996108,4437082994599965164110731023053,14605048363895055118379051963749074,36348465030176330186136438178845398,14766852084827504512073304140518104,79660492936459243168279190775188774686678399423194,305741587853746100557093773290724791044,413071665891316247504579425642878176103005771730353334293113181032,3383868265789365184691163430221826006284853042678322331141929506542486,20771604159089931939005274599822233,6155247451748783429617793649386227054006541237469873017756,142239728422738349467182414174925984676,1022715907084585098137671361014505664580826746295989353802132265811536751296917829490556638156,15239654609598701304661882421390405818825266897678748882256521479106510464444455293930,124840336024863658299262682252075565787890408381898846392153540148041193751144373441106938,370278904007138749901286785048811445253619584012777782486818722815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6927927117452669395775236081506223115185744384028376930054447721694559525038338402264848707851479501859585275759230260492161122775670166476964226465411220959630730490960208536453441806959958442559483697032122399095607324388829781456834884054783729139051412686868307071235229940199202599502683627007423640832631757179128916263113396271870538269551088828994954202236069563077711224093601527533707707801708684874100689230414827893395399579940996197216235306056665581985747828001428053499779457597465157738057931284297432567399343698327466175024598163889885683879408469698085140019851850617351406111084664487491768803765088983561619382177943200610274609784482317510916544053460128820582532593314067949787910757929435604788900487524396557654675802505393418090977727124285032478840502031945324768143479287880175559100235415494105077563318121247049253610923953869326637413342843313231242833791295148470641349451780089115279016054364816513496639542695415718815120692208089147499700950637374037893526482989594969739576938217569238606028026683470276176707287118156196281255035599488747631368682376685661403557246601602433572110882590788227473806587987422118916600410420264327611674830049429743936975670556668060759456695796090491834575684782012700072089748582937950373473013521359193840745559657992497951976604393587164333848826349997256850005423801250439330850269451992188334877245323842891029780201973103705393829127769148805583927551069066836179752728874758210545258566169404809499725097077676884227538673794718452457305681573408024224396552508964242585903855450472926701682598691077127965158222131856475702189724856430496395200249756028981024805639108479071314417500230994674764507398078863351274770269622888784767413674680818231044243521812794630017994168691605267212386106700899461581262397907458277801297537548300277734525798693505882549572310799323047487091457933159415325154438299281510036183980646302766028352589960655971758372288043806659904484359914783662807461826770765756991314198004874976870381281240680172624577940835584843581592963841538851439014913520507196285111988040930403367436953563670873529438918964682624519832127482424293565687508576801775310758363441269113298727015806295025260460030662952871072686781949825122368169515431368611242595034657916795751632351372844487937752953106639507813499870005787923768974662861378207786612106417243370682389398685134239646313698948780551989736327115760375884433914619675824692563066478003903130476843039154577586081314591096895842136169562727054899500684741677066639747558771122123520036232201108196716612432235715742116766669138057356615644965238272205011114515567753526850485820840224063566892641660158093444424844431740523129844882064582097118676889910476331583323530640955634771891632227690817285399571214140350058390218256127221380248991176796558464466326374420120896045029235683401734895832101334568312769823741297454409128842070208434066893122221215724166938353039728030618885244203522637465395979157641721548376)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2341300881777161219535163002771723456517127,38944762046103104066176506045404337,20771604159087422911487507434149042,149533594862,337644439194159096572332202881644893423,3383883085574611107696605831524477361114309478380157118726003969070364,27719772608750317767862045826263309321589633986947220637606067868700611939,3383868262977174552410095959071344835443251860052616341783782650647912,34887794776707811614253449079100785,3383868262977174552410095959071344835443251820158064294501019885344194,25962752089563983807211123655054788,4536095224758220198756466628037,4952060006904763897976056321478,22068687848796335998934887491474888,42594189297145527381072347183257034,35374632025900666463176820036081100,212692057483966287548203083734434747854,1436882652777240755006518861403308739207581226020246993,4001278525810157332264101975506,2177945404801393765991652593900755492541910,4001278522268382470111868065239,4575714140242945341170752361944,4912455596463820795857493038553,329669314529129430118844100839923422683,233954431920667086385933130382164006366,244597423605440923147914468705386665440,45191130075743243011988127459415521,329669314529127012267078770800868201954,44542568424457712653901311507502564,212692057454248473050364196373801211366,41945152189828673927506035142104551,220668399459952862018772237913366631913,416363076617914997764791393537212502624982666956253239169484690922,4555904682500627811459051951595,37321971173552990790660860997408236,40242687689799242288995239051302383,30506011848044368562085525836174832,44542092968426389558421815418263026,37322020676646714446683558369596916,305741587804222453912633502745214981622,319032975336057515630781027820275504631,30506011848043777671793419247851003,233954513109726621992815307437795218940,26611551472501694331934218119288317,11329583976513021703416182837739968187210244961579357836799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 119663632051812454468448968522085722639869624921534955505621632677959988777046839327528543536106310917557259720409524215541759743195751080670372988292316772680398680884366738707140793700452786192065020009580063593059491820636482887954588718967492959273637843824435713973834493502029624640232953287912190808455867021843589448425374211438618700208408447010075184074260331810713288626626251681517097248601390737003394826037430911553884027554543380766339894056798689090125928019452506933425509528412658551892922163117431373035804788577190388612808859073806949006965765965158530211681817851211404998801141505433460495113042807169081459594688919942614874172150350575128528037295865743047793096400577842883905354245862417479932675342660364757204952476166695151760257651091297819664276472736257754432521360608776653989198475340234332140238201247471435420928556195658354570679668690055828085862381015728426590479672243861878228518355188794211809206702416732695733633206871234633909054046013392646955685902250765942978956100972728914364375092853727243967639854402612200174631161506099401373691010730514412474399548677733187128776587273859557518646022837749896527182194658906641279636987458376351545061001723173229911684313808238634695094599875517340039503860301806501684674726834353577881497152228347371322848303986082234756349035924949112682623450645660670062227822682187731900875690580434033808597685785885015036864764347382612568819605761005502696741172886297099817351070956979149845294533898388882494610848810422698612449193921117952534619950669607567951720645521374441147494872065293913628864857138217898359884748573277958264711039606993373938428269101023401866208877229946180092591599326393528150939212869724423159482996531511511040411717802798349062510002205895990788288676401790995972516744782250092066725033469795646930201373719908065318001283063363743050814158767703607825389682919013496457862656532421310829259197283350001871451557430469327361705185594498490092369626083741083743232382498321928668329842997947543677624587247731496910078034399040641346590259321648264068109280968818198431863469982706652199915660004363641014207760293724934203464795660871314344440563243852893533016406684238321561765345118661367104384195751774189969739394732958929537938825221864797747986190146657907935600194809677281722858937096781328710550906939151985037587001076157756291339620990250987956691568678911870799802383634005724566790472143389022289045735570883704636660894748939126136753723576229121847392212349922317462717344338875158731410466128341221240468254820386215022364705383904119807815221102592259370028733041281882405699330876632881030848560579090056275064130796196688960686008766737268167658409920535511293424940255680952399132970378550070324779291947667255621890333850384948851797700575396126693446074606457980968373790354745142691175434777903998384115707023478343898961408993821923261644207239063015545999227166908083678774705860363511936050052631330095143847789267942870525550418)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249905249059177049409469909313231001090,5031294213457524220588436395526,3486193907448872446047302981127,196739374353872897248060642359234532873,30506011848043777960030392468936204,38944454997077333451023074685097485,2384862337841872064374718752991332957623822,44461201043516497215909047388706325,44785719597174923942692203409282582,43812262964150707576747827131455001,45110475893359959425771834543511067,45434994447018386152554990564087324,138790016541,138790802974,138791982623,139867362848,139865789985,145238627874,145238758947,145239283236,43893055861109536104855503377110565,43893293574614250444038524352697894,146310600231,44217574414767962831638659397686826,44218049870799285927118155486926379,140937827884,140938352173,142011307566,142012093999,142013404720,142014453297,143087670834,143087146547,143085049396,144159577654,147385390647,147386046008,147384342073,147385456186,147387094587,148457952828,148461098557,148459787838,148458935871,148457690689,148457887298,44866611522084816285204971438839364,44867086978116139380684467528078917,149531694662,149534316103,149532218952,149531825737,149533726282,45191367789247957351171148435002955,150607009356,150605436493,150605960782,45515648629401669738771283479991888,45515886342906384077954304455579217,45515688248320401180953658309940818,44217831937731452542039522345358931,43812342201985809133755960339600980,44217990394058842542234905365321302,44867027501375695995801217406473815,156867078403699560462169804471293449816,44867126597033394993196376687580761,37192095212952838641242,50423787154661241454383979504119937558679463578240991044408923,1505413674000315851896185263708,25963197756440607443559670334101085,40242836246231619887554211526121054,26936753373896771997326899487872607,4001239836642154801978277467744,37159692081219635016118158491752033,309729758638744421959111174731772565090,5031294213900534324130001360483,37159692081219339868212979138926180,4555910727129671834804542805605,3169281252668872081673844430438,4437086614293784211702045218407,30830500683885788332523516058834537,3486193907448908483642562451050,3723878398533908730527935633003,3723878398533872701730916669036,3723878398533908756916214699629,5070913132336810622118589896302,5070913132336882697309108835951,3723869935610413541557664487024,3486193907448908483642564023923,3486193907448908474844321945204,3644650234838872628229737813621,2674044787859293618926168249975,3327698894432680633322242053752,4753961791930654664802058638969,4753999269073784576075503769210,3327718239459457803828834080379,4516285765982939033117443495548,4516285765982939033116906624637,4912455596463784758257938601598,4991683760158784831759117457024,4991683760158820860556136420993,4357848779192263241168394655362,3723878398533908756920509666947,3248480404358026903088705836677,5031297842006212819711761979015,3882383085170482968103345067656,4991683760158820886944415487626,4991683760158820886948711503499,4516285765982812925730270484108,4516285765982939033117445461645,4516266421989107470946063881870,3288099321908733349558586054287,4555904681762703998716461061777,4555904683533645479585176229522,4753999269073820613670764811923,4753999269073820613670763239060,4575714142308998702820921644693,4575714142308998702819847902870,4753999269073820613668615755416,4912455596463820795851050587801,4912437462133768681051288770202,4120135278462438790265752262299,4120135273887592216790255015580,3882421773158037992859834128029,4714346501600092891192249685662,4734189810298395324043813131935,4833217762395335503453114078880,4833217761362263787724288038561,4120135278462438794663798773410,4437086614293820249297305212579,4437086614293820249295157204644,3169281252668908119269104424613,4555904683533591429792578016934,4555904683533645479586786842279,3486193907448908468247252178604,29856964820280173081383961145906861,36348613611995264012428742509991598,40242687689799242252902669551703727,196739374353883778023249103783383537328,196739374353883778023104979797872481969,36348613544294680262278551577204402,29856974723799454148540266781775539,3169272794910591342927906903732,29856974733472188871030606461703861,265862394982951749853871815225852303030,25962722379003041012127721604519607,4555904684271605314527447881400,40242836246231324739633639013783225,37321971167507623768632019378083514,41216391921713714539212265485670075,28558900489821458225922484426282684,40891843652658051479112226904381117,40891873368057206489992155247580862,28558900523671823896985485186176703,25962752096817538851015082238056128,28558890615315806443588754417817281,168823957093254055133703095283208956804547094124226,175400714450346771851381695739424308123924785665731,30506011848043777960030392737830598,30506011848044368562144912617510600,34888101768912445249870628528559817,244588255807735177291915140219210864332,38944454997077481061004461380474573,1611692281590177674422203279296878770132687,265862394982955378107340423002442962640,30506011845625926320801142173079250,34238985495089327314007140776122070,886073374391403111043590286459438851384822646024967900,47488005385650867809738783000436189590894863530493219662232857285398632163,36347989610424589072672802137446116,364226159017851684748678645383053285094,91714892801540740355956259979051239932860737853162,265862395022569459069324686621476656876,265862395022569459364706811967606888173,30506011840787713996911619969029870,36997412993724048735567014506141424,37321812696675042520708286523021042,4516285767311230720409044391671,37484250257423127868046414793086712,265863855375867962913309200399693518585,37321812696675042628810070742701819,11770942771933746296432997688884831961569813430539111536384,372203474579307724337596985681841821442,38944762012251852933385782236813059,163707363415856724000925370810305104239307542402823,212690516020836410021178806148493481737,212690516020761455292052988652118087434,38944762012252443301271329315493643,30506011848043777960030392469329677,2983763960869636727382828469297625650796302,28558900526089675608276736693770000,3961659608259324773984574412561,364889393821759551409513062005471811346,364228999129663235844817212244012668692,84046469741204491001260890444789274083860123588374,372864761796469046646935904367153878808,38944762046103104012139907586725657,37240900967143111301280301044537114,25962752094399687139712835882325787,40891873363221060489695665292318492,25962752021863695313050305719441181,38944762046106646003185838929745694,41216391921715633288841700593538848,37322139533397595678552304642299683,37159860451945310204367207345002277,285803329859305104825625751834766808870,366885183194205914126007423695959201576,38944732330706457938591391767598889,212690516010896621932289288684243523370,32453905642403350847595833979311915,372203474559489802933572223882201470765,28558900526093807769038834514270000,265862476172013705378482625205320030001,37322139518890485843187749662103347,36997412994933269703086823031707444,5031294214637899650934769096502,4575714142308980684023291909944,285800814810789183522546254138406311737,4753999269073820613668611594042,265862395022569459364706778965074810684,37321971167507623768772758745552701,24016036887872780005138174390310719,32778473660467661069167947305031489,285803329839493228493781202322612229954,303081509101040877041981006692003092292,36348613616830967308897256181634886,36348613616830967416983647238526792,2989177901871841599895087603149581851400009,38944762046103104048166506657519435,29856905399157254167244872430819148,36348613544294680244259755021211469,36997412993724048735567014504175440,30506011848043777833923005833189201,4555925234239507208155616024403,4516285765835455165716335204181,41216391921714895220887385137387351,212690516020836418285482280756957943640,36348613544294532688325962169227098,40242836246231619437187652528805724,886073374391403111043590286479992213703827217709569886,337644682622688423272516633379289798495,4912455596463820727671933409122,24016036887874255834744861137049443,36348613611995263976402144514283365,24016036927774563482368996657108838,40242836246230734317731287641003880,38944762012251852897356984680978281,25962128096456232452716146101065579,40891873363220765053538114991789932,40242836246231324307301269463537517,30830520495764334128664042811561838,40242836260739172444787531461334895,40242806545342526317202417183528816,40242806545342526317239799772649330,38944762012252443247225932884711283,3248480404358008888690196354933,88431287059663199562113333663126607758584455468918,652583508372738039732870895018889753183289364921816952,19148842992262549350840910433326970,11240795298959860601965833106436535297795266428,138253991962742876746046859520825104254,85507971509219776392542182685097958881253405595519,2337505251030925999026462627714,5345925186646383832476210606973275168523862885652562024323,3486192698523052831418128275333,289791500574969112473386972039515608966,289791500535351403996074101564446775176,180791640716103037802978328794078910346,3971604240612295381216374364044,249905249059174629048298761330619094928,337644682622696886934710375181049501585,25962128096455789640779783964759955,285803329829580036330057194135986018197,40891873368057206489989958640244633,40242836260739172444772137492322202,186104251986539796595883853344057595804,186104251956814728543199351196382140317,289786957275600186021736869247859726239,36997502145959059028320866741262240,157129178440825475785569305188822543174088672090018,30506011840789780536655439535544227,22717804196362452921557696723031974,30506011845625926572996116450416552,26611551471292030570492455897831338,3169205089899388377286107469740,29856945013238510993142506262534061,196739374353835420547598536856754722735,25962752021863695313034909334673328,22717804237470210811408946257205170,22717804197571378741176723944249267,3723877189608053087101741963189,196739780467530425495439910442933426103,196739374185465904240951760211743479736,22717804197572706726601647890634681,312386754247302770771063868641799509948,4437078158896686718790319642559,181245382982185712364823453995543567656016969897923,3723869935610413561348873787333,329669314529122173022133540928552867782,196739780467606594905823523565910366151,186104252313358385261837534522327177161,50825570876210326875584886906397772885015163225004994116294602,25962752021862809743218582783793099,25962752021862366931282223063635916,196739374353872896067342901056752883663,168093117060717443690197038956795666505882535040976,29856974723800487364426160070465489,244588336937373592489379103296399382482,1611692281590009245660119557938603012364244,30506011848043778176200975827376085,353584951580955029456525739244800514007,11280538133259982205459231384879490819300824061891489929176,25962752089563983933305310782461913,25963197680277837977869680838186971,37321961263987309521768161523144670,26611551472501694331934220267067359,22717804197567836786166188569008096,30506011848044368562078928765491170,40242836260739172552926703639762915,24989711416483701102559725712349157,3169280052597579692217973643240,36348613611995264102518327780743145,196739374185455022285189681470086092779,41216391921714895004714603023603692,1524566032273753859441949344028638220687345,22717804197571378561028340803213300,180789044280397931634582743388680099830,186104251976621769467129513554624124921,25962722379003041012121123461011450,289791906767859638938543304787067803644,196739373680365814850197616675891976190,40242836246230733993472114470328319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7776585122463903370941820339485489394936981048944293879086606309543815661374658892904429342857830684957379522935053909047610396023357744919815508999884015010423015357153755187545155822236021549877207229899551960564386711816624958561796034646550839530003916407113962227274495549882134228735071117241902779717061865866120823868657731689170175238107851011255053092418095488146258308373461340450801515460248248245750055651398511624061238884928385442497136816477092913367923221520157019735231421791993892594507158047805190060756631486932856060293878560370362355284008225677093428629472478087060301465770825379159971759375813032437488307415290542391883362783349726381436480290688673684803263658055356891845204993618178055521788756699136210028162966850545457757461596787516101238616003219698369402236370420762525949047210686563374118001030421270155255061708000214899169050678893180172839670362901953498192625568543604614642377022196825871921452284474360613461165511245645320318109644154490540229507552374581125200594188908435714203916024710348614605569498016567018763940695044416987397762058565751488503644960392761499790816535280511391512408174337025800454857744298653544916608044913047503625629706967018031099777649642362140665757147067564650297814791605339223899882830378465099508552686894138071719130799380578380179161383097075681197145044555341146100382103843504898233943422100148242270529452130132838388512103231816763726631824718888416353738469167059458104799689821290567852614495813469843028409676427116717257438464920467543130530032743048450944722396539323754475138440369863796099537444380395491237133899405562349856287586652768809324934468000867487962790591277866826874823070641888273661522458953675403676434981233434069032433992513151859013013482218544698030253851606506682110502354205285282759407135286170075124728514964925119578902709452161399206693492204654337438829960009405255792542131698582705128030056264448030037755459274037496458039490257491605362100287948232978179909298290521946665098956347366668761190885782156985675586479367607676296370687468957147409411056598656477559228356779661093159189033602417905190082006667353687532758161217407059444141116775258307534936203290093244005667739232195898041075251441964262620852573502945302883263121745876129010358292919143922182390315195461515471009317343631030904927728043337861091978863184339386092765291235634336548753336489216252214915703452647708992613655631033204202277448454308336285236055145563435270303912441279309063368733534925598397551997698431111315898031962748212373744047941198991330645335055115880591202845028726249287808811172945827361378222998360968508768480469407748068465277287722438365331727901932954644353352734465261123570365004680169905353102584606196893562474825599202198100459679901670165340210313955287715341159728755060979777684082801650782190735340809901690949481240818056546443022501923708289481299997988966613377455938331104622600249159384003121157025886307281335684224166055371805399428214297671263108078214049503952172821902274662310947125179697780268696930382878062767228317857280275187935515264982464497842365648847827276719864314046929392131747188892200646305861161733606943566357395241127290428078808684142373691967706110721149896102068912353637973335102168683376562587555143340836947898921188666979975956331110563344642083376829879484021212104060839626795241372282485255830506513615448787259168484567902830619619167991497134930915669406299241755483779158272477458108428773580158950569853426520102994862177634370699725578741480626478059457050581298472268211533788463869532201515558628970446172230642034353019291083711626574850361927273860741212389810876867842238512028130397526757239668413793697972523885774203288564725748346870083846202600784281907515296506754008056874403360365179399616253648365539912581196199655860049024848815231147314734964008853961714050384959345718127701925123904578676885782804055321824741618741276122664621794276060956343217797220090658923173881414607012751361501565641414520115894823813618171610676831048967644194861187022975854050283882875439141787298908199400469650345187159774374094167013399793771558549462441162696198414181555406034692898435961100071497799352551222840762058244500124821110131625035940162565090114512293507084694502323591636837807846614625047401513620430051622938684015460898573560)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [22124680539817591831485038769703506774580434944,25962752079892577412450068075026433,25962752096817538760938691644266499,36997412994933269685059215350306824,3723877190198438993646545803273,212690516010925636152086164764332398603,244588337016604173298076585511359911948,20852535692034681337991861233948699,212690515951494842859830994535776786461,227315350279731086245170045999448266784,27720770210699141277111298297369011621330815167166473266466159899437013025,285803329829580036329624637465257285667,63606787785857039964202,521068428945291364551727151,162184233775764140360870569237741705265,25962752021862366931282220647487539,196739373700178900107861774218004011062,196739374185451395507730837582561974327,22717804193947110417871014550149177,22717804196366732980586534314547258,24016036887872484803189796556544059,30506011848043777960030392468412477,28558900526089675608296528709916734,22068687851210498055109441380161600,30506001937269170889537466087020609,59463573735482985338868675372030200933186706224775349429082179,30506011840789485172573072236779588,38944762012252443247195142530570310,487125595918429059119628072290806563644664601463162582816843372615,40891873363218994166107038874835016,38944762012252443193167342312888393,37484250250168539914656309943146572,3723877189607710771739761481808,24016036908427175359814274518653009,196739374185475575499934724654927222867,4912455596463820795849171540053,137396854330707343281796321957309746716196748662870,233954513109758058639134019448673933399,3486306342124979222029355456602,3724005335744968292979558848603,1611692281590177674412758276099764379719774,28558890615315806281448172446292063,28558900526089675536219128696707168,3724019843740301400874963179617,40891873363218994328232227413596258,3486192702655213573723934169187,28558900526093217473210867515955300,40891804034950016888066559675471973,30506011840789780482614431218178151,3169277634155644630609611987049,212690516020814649356425727430185982059,27748455833809861944499745350948975,40242836246231324739686415571916913,40242806535669791468595893700565114,30506011848043777960028201499236476,2983763960870122072414072681200101874047101,265862394982954168886372903193915431038,4912451970867007538901256018049,25962722349988821341376621411342466,3169277630613869768457377847428,265865153450081387399248813215248291975,4912447133983083493446827645065,34888101777375073651259213396514954,265862475835275876673440246468148992140,26611551471292030678585444024490125,22717804256813319127191388202571918,3723874771756197643273661880466,212690516010915964745421159140854601875,1101589328835492706535297623717835017591527499884664982,4753995645838190659735691204765,285803573386873259675482277098955413662,2941499083746621057438617540774,29856964820279139865498066783344808,366884615009415469799334813713528625322,30506001937267399876005604162312363,180786691055414826935007816193742739628,30506011848043777960023795399170224,2814900154965600207172963535608499517069489,1005799587227802531683960924766967008064160680210864310,36348613616830967290882857672153274,1436889230426796463632891239348912034877925350083238078,366884615009421516494486259503613974720,133427140810,4536115777825355249546074101966,37159692092101738334143883918809295,37808808427581106196180563319691472,484814970777868088527395025,21905774902143333542426947486849234,24016036908433078317917861574875350,3644641772357937108058887198935,29856964820280173009266984083822808,4437086614293694133112160032985,25963197755239945819331059543709914,196739780467530425347865957849767319771,3169281252668745956693143197916,4912451969686361943163406817501,4437082994599965161911707769054,22717804197571378741172325897738463,22717804197571378561028340802918624,22717804158882210558498054978410721,22717804196366732980586530824526050,25962752096817538851015081432750308,5476944164676928099755417082088,5397684562711358952885683886313,4991680133381109777699910097131,10437984803371554735417746909729934941390215404,25962752021863695313028312264906989,3723877189607998975727633209582,3723877189607836898917606004975,3723877190198438934259764467952,3723877190198438927662693783793,244587769029904690242607232778732214514,4575714142308980675212971579635,265863855375866753692341680591165987061,35374988619123491063346348387080438,14274088619341188819839401179447089757147404535,79661072799406498990828966677110565560937590921465,116933333969643018812124374463653944861820362955004,201698645310836109598556115135171973215076668250366,13756302622016330773350780332153775620204559397657137125632,64492231501395098441989,26773830569670458164952863059581191,43812263020971992040116267060926728,29856964820280172522869428235573513,91714892801540740355956259979051239862490114398474,16415090826825213277978609480798027707323521291,2047372673828326108799360798565742073092365,5797046794722860128326353770934429125824163870228904842043767285881102,4753999269073820613670762748176,305741587804222443877532664640368646417,37159692092102476203906832300874002,212690516010896621932307325074059073811,13266664326477587247003565905933206922536175116118479444248,45515688268875829607345478678321438,5437313155211261957641855047967,3169280043742926342063968491809,24989711405600417246976269611571492,36348613582981044467807019990554917,24097958833301447425773591923267880,25962128096456084878763556424653097,30506011840789337598651277476895023,22433420661209552230706,37340191655671083145523,36348465030176330114072247071152438,25962752021863399894898354881599799,194752810016266524443935567457752660329108041111870,4753995644657599039016400853311,35569376273392911096128,337644682622694464507413823329137170757,25962682755250377395092883033856326,30846685390612606851399,31436873228929464899912,359572319579343058409386526011871041865,42270324387911640448179327707257162,25532906195880575080779,212690516020814649356227553649929001294,40242806545342526425350395924060495,319035490642062546810317863971134740816,319035490681676629395759824617163299153,30846685513757909162322,33207904797183890266451,33208120996354283116884,37340263730857307117909,33208120983160143583574,33207904660844448422231,35569592367010187680088,37340479798086304635225,35569087902279271029082,35569088025424573339995,33207904783989750733148,32322425044052719802720,32617500878443895167329,37159692092101738279995128829876578,34683608285487542409571,4714346501600092891179362195812,25532834120694351108453,25533122368662688864614,34979152441463406172521,34979260527854463064426,29665913599521821661547,33798056470364287506796,33798272643146401290605,40242687689799241676373721484990830,337644439194159096572025925095593187695,175400714450346771851381695732783174006000434387312,2177940749988112413645503076523699211868529,265865153113343558693827989165887199602,319035490681676628510045789747369580915,37321971159045142977293001391970679,168823957093254055133703095275830024983467421964664,265862394725460220944642957305797253497,1436882662589568637706964822320335444765721230605654394,305740289611151066963959639724826139003,37322139518889452248935698279274876,305742967057593102470120502571918006653,319035490681676628362580013708703537534,38944732330706457668276424519817599,305742966938750859436593759129984145792,337644682622688421649203181259380595073,41216362206313673724240839773362562,36997412993724048717539388296894851,265862394725460218729880615003106154884,366885183194182940403309992635133434245,265862394725460220944642825349101001094,40242836246231618824566134962493831,329669314529122175530332284175172344200,329669314529129426428918825336045148553,19148843016443869053687161038674314,303083537579696611559932339797715687819,1481023850501630978185743650274614725319052,1377018814961397311337922372271114664594403795877337485,305741506674584039601748245860300986766,37321971167507476032556424881609103,329669314529122172874001137560996911504,37484250253795169637294854692772241,40242836246227044068126224663812498,1377018815095212671564847581151159802217731781495986579,305741993452420570985492789197263182228,319035490681676628509307166423131986325,305741587804222453322986210718084864406,303084186616814806974820963500683794839,276499951110654046887394198897457469848,2177944737672099768393121896163227806046617,2482865657495024521249288380165442782206362,108680465299249100116450140972938435757167590015892010090207643,233954513109760473243821999560589941148,2177967334548028111962961260883252571904413,41216362200270815513598770016786846,319034273459790959834652666715211143583,36997412994931203487450418257697184,319035490681695972651595413098894825889,40242766921589124758391021220960675,38944732321035051453756143542737316,324351753429644611130101180045454383525,30506011840787713942824443169249702,372866709145504501331249870987651029417,28558900523675365833977211120032173,37484250235659953168592439360461230,4437010450491282843585693620656,329668097495384043224927410525336869297,40242806535669791468595893162777010,30830500683885788332490530710002099,30830500683885788332508126117271990,3169272794910591327533938547128,33752148201164298551842643976755642,957917871879315626062822910633974637382914666137917883,47488005329694070889270228585227670837490566946252032219883834981988178364,329668097554835392978500526735466338749,23853123972658047252902515537189310,40242687687381390649757184340433344,329669314529122168299154502512848509378,329669314529122171988503317254758832579,28558900526089675536219130575755717,29856974723800044570458016686971334,30506011848043777960028193713592775,36997413005813306805456352475453896,40242806535669791468611287131789769,33752148195119669453769498103224778,32454083870705731396463146419362252,25962722369331634455210688206870989,63217439649027957153272419904682924933868079847889,34238985495091836323404952289515986,10142324025361441522929803233073621,329669314529122173021575090150673324502,40891873363220765539926882532465112,7258416758806454470210795742235712393761575604497223817690,28558890586299815633187393902516700,2177940749988112413645503184742046965012958,40242766921583958967374465425054179,25962742190879372856670636689332708,40242766921588976751985115715246566,212690516010915964745403122748622674407,265863855375867962913309200400767261160,40891873363220765341770689898256873,4991683760158784831759117425131,25962742118342052648240021454494189,957917871879315626729303276458142297520619491906820590,41216362206315444395499133776534000,22717893406630182542721217735170545,359572319579343057671498748664979495410,138253991913213185178547718289151760884,11062487347334487942603347811156493484757686773,28558870808275177769400370908371446,757360023860510168089579859809052980194415648904419831,45434915210391619867114362443504120,17850580627670784019371763130014201,2337482280554747354984036801018,2337496788550026446072191752699,2337496787664582730534133275132,2337496788550134532463248644605,2337502833917084354158994758142,2387005926754846318955273492991]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1447427708498442069491380712930677601555034756832297757889311543452368791377501494701886505651788498602274609515605695750827850910468007037670190345423505315164749838417917509346923438113659879507384739006016338194258409020112238625187172451201279298650178013734112708964556886015864189195688177690596373239368635103501074505459978279586022627015165950477963621403385107667366753678463207921534771744935388055129440487899334994544714543718448026117965223730250459083058565858112013383625549086664383753300485459104575419776915446898533019640886892173239413138023480607982497290420433800915947963975705833996131545766350958557483301284104988528185634084708895972421605426369945077279964653308625119485874123345582522798439112133248027956351487507724831930829934537864566029172177531090341663784926169217074028015128188281086748634092488000472875298424731270493907191134961368338986883242772364936768786636056068455953902833157500033743971860317497889179700822934941380067214825220246908294297193621471310420066915268009508936880891484722979435744434600032785717065315827592336675675765112461030004496940773951698841950320287069443516496583854047792975085797259758645589827959596586853194951805948628562850348339235257685003185910193982099152067512696360435323863542576078444856149222863980813149521064716292077031415594726875469652423546456718699497995300451106366442552666965503097966225467762275935787941319936047886841745128870982915411042368772161669330909643210462054412802968980304369047744748529890938658623129514795041290733010250409132285171551955818204483805588276578120835231810212058606647815513950524247407124891417776661945793682141782987961140504754162421469855672792986153933139256682073943661280636507079095083770859553209266256248403056193235681285350992725111501895285663948515958592976237947457494076144376208760174179224881772780985975702113417503821394172550909420337852300867601167715719153566711691506555865631178714023272923132444879373890675411958589731785820417725832118091015594980821307800149488391433342938507491456695488144252758026840337817418388390296341768986745025088678798360432441385483848408231056842651299198935389071129636884808693769627475918926107042729638947869178815905118719026177760787915986689695848258568035819277756711938949637644380228578232331264194236213453543853035696556720261638063896868183622385414761570444802535112624365062125478291549874440336664244273117298374530538401105277097582885042347117279221877216783511580466649594315288317197265383801386283898416297483729759607895746302615311816897922525626317099834446480197567575390999929740026917067336416722548648124696439169636764068906775333317081427842332271582189161605279092833619208151897315452952966295112752507155932011874785801106068232213982426307719423001980125030702307414133284301475720256698549652053119340059252461996950301262209954689175158949868242879772417696602144254030199156710507904653341199210185636333063370126232834062428000863570894337610159496164059852378216996075983920034617008151845566341407375953206664612877161870200228721007519083855399898578316487930929856740509159085798514824171349972157301588972946707486039025033449779871520211283022487518118589532059105357345268246344729341515535158495153853297792133880581866286190486681377898873791720292322468666212082569983548133529055646527810705080325337932657762895837338761488349567494213948588493005282238371882680675842325457484615616309778475455270324969644280923918241654545993785866939259840447666750460292175856219998578973345081205659248549361038204293177291541583273687802945708267630639158021691140101514555152794039414040417957466600685047744426089510775251220643538230934325997325128475639746401521341801267867745494208438541219343017093654894089694128204308688706101250337565784755000655252655423099629862040199435393292677070950937710036513872812249717948415484546562955869437102508525041325754468613180475233663457368041005713152808254012282258592739520831106492863172095035006962903602296747817040118489369917730555811161803555533198678319718486779916863231408694358626052482305924490638571999741022607293834599968181122377625579505333817767279545363284755370499999154299371413098813519490866185904337526901527006034950268299850636056389382850374590510836310685759771401998)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2337488326069397230059025701376,19148773691793109657040775889394177,20607184515562203670063239972426806653237172738,175400535984487510605502791084166538251583221242371,17850580620416196084015860346886660,2505848170378668872755913005573,20528027062451702244878707438754310,20527908220208668718135265504893447,167352464700290156594965065758757436942865790507528,19067644053388833872621995821734409,2337496788402452493482515339786,167352598515650383520173945803895060270851409156619,19554421889920217617165332783929868,19148773691802555110586853605612045,21410000446362891865177235560117581748768446990,13266170455844924885386896114501562305582447232994551372303,1393956763596273130698849588890368115055127,4922359109693563200872616729113,13462171238340134492622881656990468549127444458930342304285,766335835630845661470992131706669635581174260016192031,6277823168045917051855207402834006567785350116406576388644,38944762012252443229207136328718885,4763856844450421086705462909479,4922313169478949761892550810153,19148773691795766096273781121718827,1023690334131977337424957654909690617371184,22799092311653384577741966363105843,9456430744209033579670722186801563644849592889,370210768242090067262125696359370168892,40891873363220765215667701577128509,3054512117051066230817012878683162127473214,38944762012251705323402161348516416,7493878033849373048302736767693931019592309315,1520660311892185421788682554043998296819376446612544069,44218158821611262736342963207117383,162185288827504661027269398704780057161,18256278336133659118347871094151755,249905167909729173813321260888786508364,1481023850745009956058883831352976476478031,93546855033419252019039353671930781261170902440532,136925088326930760595301629074065332822,17850580627667980114272559278168665,146231956214627402597357637595424201307,304680891188065929563773533,1225144806103149778025903184647731802643040,337644682622659405658518898293504318049,141578441354150378592895681980552288868,11419359154224326066785036818588634087145708143,1679253699004284626604915870267971656987377222189423220,5546274849882225553863759469173,337644682622678748471632732360299616886,77467080656571704037645522419373141120500007213692,1377612576646879635614740585275756271737470,1393942807270115928941530403698914733169280,29938936276056856999527197572897411,1505488639208435419909559261832,43243523477422841977710371722762889,20446332821815833616573721490266763,19148654842305228796392688241449613,30506001937269170889530869017254542,18175237847540638669209475918535311,24989711411647997950219589423766162,1619383284520308848422215799363606720524253834961853075,398258307931727567176948364730504633402876630637808046195861985940,307070978079099702404504934646517701269,2337481070742475115146179615382,1679246391050132080079879364622315950503486706030320279,19472896056278242406129368826419866,132937404577323368204012283503846136476,120974352615259122691546873347147602590,330327761951383371345658819254193527456,20121933163596276451316398278875809,4463144892267073285137925789926160090047296138579181574820,5051644133874994990240136027133720056542716850098651011752,54885720307371285201019159149284549200728815683470764440916216162254625462,186104251986542214742670987780149222077,186104251986539796595883853342446983870,204720584246881338859006714030102190783,1524566032192604377716725484127992072641217,42270324398794924303762783808035526,2941563158437869562961677032136,204721233283988656893051901059554646729,1225157434742744629909119313592613794847438,30506011845625926320794537317669583,1225149459374769920413881890732658852993744,24978228573137909871859982460410722200188459731,38944762012252443229196140943809236,150885228102207156482906656400770439894,93547345628035547641811796743501810342506040761049,1393964076459769102956566077935074203507419,170160007765086287672575442036093197021,159524723336574566287133852779850341089,2945617771465679970269035036040815633341154,337644682622694465540305390667305687780,18256278336133068678422324312644326,1393961418003945892970163009980745885784808,22717804237470505995342922628995817,1393961418003945913521901943429441855789804,337644682622694466278175153615687752433,1487686276389514534842249716874403010519696007903156990,1393950783611883977854961485662001073593088,319035490404370806155455227527166532353,1524624528528546608330821050377145428482818,175391615838862574185930956338293479766306453035780,5001541331993214099486094760710,362232479233911775702926762193090878215,2858456298256038507907365901228752038337299,30506011848043777617684252483951380,10036516940631206325216962810600213824529799957,38944762012251409959220845788896022,51427927413587528830988414364906824581005163807710365033798428,19554154459808751045490203254070064,156866997591025784887606959978268171057,9456496089059172862883842097022919493389163317,238730696710380494731008416262845944274548990973130369387029283799706868229801753073785668,111694650957116006356741573428511924901310845115220704864344903,202063083947292425474191993834082590116234738113354,1154357432746461229925643386358221603642187,30506001942105612037758934926007121,96422560514633731438163769458496299876984469618703693676911443,319035490681695972651577398700385344342,38944454997077333360948881503820631,290172599968442730614627160,1383004394738631058668328748215777547506540279411350363,30506011848043777960028189687061340,40891873363218994148061854039776093,329669314529122175530638528949833538398,278657405172679254323627372138402280221244128940014042685929818967275754232673,11419359170176684787235695711145118614606682978,13536437413716194360324283851785842944853955752043125250920,1393950783611646293367418692644816489651052,1393950783611755228463360477502167948303214,6277859091391188649539752014544485823126771377189691857777,5476950207682244258469408512904,640590789081890408773049808009064548265635240082676632,69180182190716853482256714016636866615399028890003477735707938465502994060584883087164406530264570819,1393950783611824577284814720853102765382597,1393950783611626486326790126560417566792646,67342018786995833716724201686769740809364404689431633959446446234887547204388987644523048197145064872181518932948,67342018786995833716724204670830613133649964118108232732170231484289861465064921946863142679836077011190493060063,3060325610301572770359120305121,359574185808670222253657781273946069987,3383790924262980455726114675519764639969537495432521604219412097899493,72151870746254936874824078855467862371128052991835730583801094314672470269078888388429415854955413952217753951226,273063546433316159095239084359605425035084039111935691157703633001743304287483579014421503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 44487698083181995757539436519902270437676607606619035800291406710165785462545450565893421799731711020818442700831972456809504780016074034931810588622680830050707621416971726974855264078291818774121941016599897623109922057822347334334566235850680082629548975173556450779903891859694836225971186631683891763602027645385269437033979192766827350319293429341365594605655125633425896671355137402648952882340291140857783413917550853589046208474733411268682200947884381870739127361744851165572627783153616169932791765318826744371868234020501516473134753920157894758415416120587124629550294127847326836283689215806669104391155119760941463084474999697611853837101965672140455667378616934430964707481937412667728224498736444074053436377803867625863694284487635961555804491598610436558372481363072996209103233789523170025031498794117376128093514170593931567454201371905984244016067499003962938038717313449824970931494020473918306942577079555154897236277320351792104742579487029616796550536908594433059287811163338612662355032834732928578829583718260490212338387451851324592987892872723060139170433003392316423329161115910056695614384909832849356989192765824426347909597905807691767632845720628034731327267354829291353455369655592346290002812355942037107289479643117769640153956477741537528501422027454375943748171475032419375385727346930270700291605098209249361229128838760372028951995972797029069711243225262477769758564225440034192817621636702185760225246083900395838156861429828992145594945292873631024166825327207642567910104480281133278139263771210313923922121868216492428862709001774938218334482539664103196106025592847759565494433078072201767246282829895864506279009463838114843004788374053966701864879816229764042564670137970520714464236832893146060322725427873922462990023777374938659103297187506103603732767000768862383695845881330181968742819519911490644468941570846550246534645326544962869556416182601637485272201712827150978596252070296381207253153047913717099250420528837725695728756770743023612255435060075313621154442032549702199550318377016784199943944929857253532244885581387762296739255739813367620609407648783354861430731966315890841856364645094009645241828096004273266794670073104456032040909976490400621696097151316711215975328750277423745102063317821690477076181262125837384790348388793369569665108468453714924955621911941720187224393539356606339382204066215237647796691648810700951498029306893136632883941906844618247442106772638044483411332706941954053076824015944438100297318691288035722214366042357094995864331446458540429358016840473013543857718142853548838387487280148251556535148441138464384731694595093992952596688318063686129819393988577718593312193146977367328616901748700933928988356324139454503853356265620863985733916230949975694957864901627371483798522055771121819427451621590645339363896703182627823003389114575074854905303494338809954239151059150973236273175501364702625159043107837059591037632550225528481324395283533301376713476279870256629999103357938650305908329523099560285547097372012893328609043454681687011138631941946898617697067298694620676726619553084282245333521373086185010549256639819492305067361749432298912088208940406794427595413838978855852766718886162229453080378840378478666087417842829811771218364344816156251761873982984040965750143975942047900748752859093955902882922611234865194681486689620719004189187397122111537202815066974801448300893723797382622)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [50624065979798600865027561077848959294703986432373165860166677,4152318912337411259466817559874091747638557574683507306629940652547095,1393950783611943398976847183928390371089433,22068687926168473952010093023468604,367552312408992277908090785393162165363,319700104471595153943091194796018605173,338309296412583976163744493639943429274,1583442398240398504550888891588719260814452773706013861,186104251976636276576748716322606816467,20122250090754181502035651380157655,2783106833409340887774589131993,394954843183395291245635415146337298606906106959647577651735174408,1003474277064142133544199675980890592121242795834005348938805140138512566599511895927947952255525766405393,3383769531297149444101844797914165827647860997462157516653944704703769,6277823170604035631597923543973270124524035808443786435866,618761141087736486368738587014712371043508676747940921193240567074,1393942807270294192307187498458505038896420,30505982130228099601588701602028860,22717804193944601282332836420132159,75530330530735301715515665626097229675398998847209654729612653,1003474277231024284784862445303307582211898127087185171935388473039395267247561871359841425343582243495306,1393942807270353613429073196716099317112204,1393961417030271395795740603273219605634446,3383790924262980455726114675519764639969537495432521604219412097899920,222816049447604820837015952093180758713141771138473692171062015528065183727457238883343799,7258713083014374285669091545536184762991419195068871089628,4519246380261948416019869935206597272829051661412953936050847252595822476728610015749531537086991227176512128615335435775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 940479379162758142522300369110528370433034038174871962347452035020325722114708470976776709059276372492642772714508470224669010423360013759335041174929441925190472024887332804800776381604727078661640175294060157812273625878244392371680668703721296921075480554029526409985224019998958080679462010988468558180142619595072009031324007809371231225385911447795650465556742089557796234803294191652321815469181499458310456111470041915636222490523332240119933503146870146599379077436325051922846694600424941665467698959793409151753081723613243351589202993463269210464905034211779597884273873770585579780117945260939590619471422469396501337944420366933155602387308392581447021978849485021566964980426690443747196235713779531720278951338555987361087546835976110776452278142913986510785335583757309899523731108338405174979355307040512536517287956653637999047315313682366330078030062592318204737523452001560916899857024377087782207117301106761747222213370547764798013945822615841735394008888497542154799471754853294278374129577147924845507787423029954029271551594305529191775427349019276250517590129033466357887141603885867746296245924454585603969142890766804325484227075160139305678080981756960034938288217052732053940277349638219660540767053986498903875819325987088527191199869191683368760728103498252382155179884675650337829326286504234495862326052017078082272897518259213909031671300748911970695748310906017837964181940731273868361376990524938142525297764099446492136476597731596129572577786896278215483344288487650207795533803885327900707640317025178789508725385180713146226715876412935205757271092615548963115191076196189254725054213909835562285059911293320302194874963210146976272228688150545362593176687724193140807043040306064503637082450405086263226936273035057844117901141056043187936043877466646540910509002764237782530919876877490889942157360544824443530573448840375592631695891493391829731192767272932197531290897933677458311913076822688985146816566828643984347828607885464012318916824771752298982056102125620451490558172361544091002013048225364635385447290176947558802416094216807589264657358344528479844572096281405172643888816636013134401574849819372978924228087340339373533356822965960016757366082592288127071691404697327186841015348987007267726271686278951328237933563478543405173193634488398139695825085441327151897129910922444164850167716046104352728400787020061574857099308846332899900377119672114912313241792722330360608960091794441944831502478370182545354693900890622634475033785762036938601641879882790238422316998501315237660882372395940685067206025854433336884702030046454394543566593869120270606423777929833074575221463559316598845435672597369500635658418335687923466608372366701347578092250746952475209929911210102237946761979879101588338687535902157931804467002808933593083335958766231108433613856546887131074406341685702122977962722604108772204210557857734198978640008526300140)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170157979098273340065056150185992363571,4519252540432924793711465707668395883235523205903915993727874382694252654392079821818984363116865224745091072879931530841,405300584579955423587663509274602059757788291145131507599624101978089925647970,616655778060912474394547854866258172600514007599029911,30506001942105612037725949577174711,335650840421014144417936879519382740671,1393964076459937483353647823101156454407873,101031145088925253662933898919120314062,170161305344121271065965670033605107409,1524566032192485535472954087621601756716794,28272802006253517255413830222959885648305278856031532782602630552172633885,517877265604837024999607653955642206775218305543741293,170160737486172396063055233063922016117,285802113053397515004530094914728828813,1022704966155398107551549169831805270099834693705399388224227096436213852021605368645267070862,149555026204089692279617155246125064080,307070978108810263347354061244096683921,136925088168548189340297745028731117459,30506001937269170889537469308247956,5517618569135780617404483031624379206737138666373141602203,140914395283478253091671488996003585951,163699602516968848463734835098465562600246298320807,3320222391639949521153409891771475925323723243705640652383302896019990555681922996,1393961417435949322606314791787679911092150,3383790924262980455726114675519764639969537495432521604219412097900472,67342110580694895012640767832713399768190063672229291070744183337278069991276669236130247848786122145771179581402,3557538295207041433695054926819724359935867048014304402196403057073019358563377120,6039449347808748864105672910423940596838220559165807127723213054386154,4519252536524362757768127897481150976440964505416449401152629376933372689974922451960946675697838159806478366374084321279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 817535922325617178092659293374320820932053462758289416738988896821918204513016778763590282742452667626487985287305511805721529736912139388011569706030718439789035658439602112666143096595479272893958888630308140719749245804569947961261061929001937807319370636743690286693752938766202117899946585951988391746113484951724933104512271732510633053698004402779379361830463145955539843010008701379743321338042139976064227400173390252175386904172504571919052712406436256173521490028659058413849825838074206785802420291530062531873499959247811511135925439119298209820346867145869154990337657509692580676432832051252758988853255190676359581621312117595026977197083229587619468590529072749132186394806046511715379571547755198432401376624502258340989035496700331323806829614701427220289278523951596361961027946536291801893188188756977465124456919990494203066571835523695824570810222899746965574703664833850259257066137671637215599962892908676135130895622285470762414665518111080015745107169588392897387916844246206206425228273457826444607751817256251636025112537556462420819148691378087837975847923265514311416911872008004236398488571655765532693162965416123090805364461007168847684579212112254269627588954698592194400332843622550434368723317881242774364066612581130012425617928557990580290461154842936317477238370769015313315774868301576600221359096104472110479678025751151660055062751679239974642758791399012483241123888638690717587489004601321448762592278494255413499808309441062881861530318947024338752602733482901349003436595007602597972880107765051878698856524800726332573569838883578645627845058144584690273763794584332621627419021981231574681163207069575488125164802479614702276289374752264159067485038761276242708518576738938567939473815323766499687243874268841328703712043746460519670006472755713233629191456717827490415100806866271118643806504248604160146218484938421578803698725826696651698492826176524039494671920291695213887568334371260875892054598820325179330739372803298967575470435982239717192196977232286533388257026090790061391883533399217605646231703667941906117625360256480944849320365640487328621059371427487676283938043829441358019825351289834615098402156087577400614246363838807579795874018119029034069370756222200497174399048593388555986901292379407297473958781984281599597390672021951029998455172898888796345703439887290440160717556447088886826334360532558530034145834490000138301013550935410410867521100958418744945624330020450017013310519116495417619719610570298555236876337078756767867932179131897246959253120020405223765169869249332215821354966650670412588291707022444606342589688647513863874479593643172900957853525349565431507100891992363203341193017989846771327435623315148884123250180874178416936544576927711947922373606580215678228795979937139358399595005919759377250563187784859887210565630825576295876116210240036352368746359127590984321365725)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393956100523966182942823176541846603669576,11419206691770613081462167525221415474873081931,37930559479656249827634,36348544258338844324355649970381119,37930559479656249565534,30506001942105612037756732144656766,37970849813664483375029323817427328,38944762041267400769710189517480340,227315350279694818322863526147483541910,319034922496894649172777626191346114967,170155788528709076630406241710032658840,1229767792306791221400536031399200505303916861617682595422795343532288251638668122361925724129641183682992,364228999129560476854984011798878462386,886073374391403111043590276555918537101780446831976884,1034939117892495664712679640058809801800883671593775245719048845016214077746745456784616563125,289791500822561956476607513468725764534,40242806535670381890522439967318455,167499928071442651478546424434592326073,14274088619341188988257275404322167112843436477,618752301653396897851424521071074651589451594163782705175828406731,1611692281590009251704896229964338562638284,126335341539595003712899724428257030276113849225867214778892942328223952440880517580169678,1377628529005738787540071811617385811124692,50021464246120340026734893918545456389522822193365324617327065,1372102919464150566638032043971118906253787,6204287327326511208685888205002497110212502564025745908194,30506001937269171051664865461281252,304679709065221345291772389,3179183572912907672899575456234,373573328625332811714045287390868956961311831508973699273402720749,25962742176372263093368073793872366,185622127300194846322980714695288696353679643091440,304679709065221345291772401,1355834505812867742546922933721295384846838,1267729188228734577747379724791,24097542889082109537493293064528378,26044654211032669898192229187985917,165507141684209338528090227418849714687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 244099295176484698493624948980711806859614047768004624528274017246856665545374693599367426633835373817645214077357353841523125674019175024956840794110608412432699244015495388931354500480737946183315185525603567674806734296929622331698343539623315521671551049186435540822427249554872348633339331005750900369148693967874499273151939079608067470358418228017481163056911781192023672918811072194104441250672790492545888333143206569537175942331255662350109227214407782780478215338415014737894256988077472502903556740489133863874294807173931258725381716712712431672291991841979455615287460438849015038369506971171717503486765331762408756270664675786359728022185206917180961364452615868569177215961482527903796303084872755889213473011901265946345648756559709273573870990508231964835175428739545777815432573427208633451634036872807659056916464595838857159076613694668257745319983438329364835477615490250898068127088216610688382451209626436168756442928598795764100312386978275078790732160865308092500700806966578872939107940290419263440940424201931479350446307832333835995872137959193933134613286282007034014606634807744441346891989623552844970367661204893505235843785933205944676722254687429915546867315070083266933509776448570075265508026362130928869317007952833690235102431558729756666571447228679521802381553894405274629683704847608587169695082530040456964445000117917956539746248086983658044788496545531579930535485142760840234061938746493895902180712364968990688869405727980410067637097987537379579251805775119422252191453217902591408869954099716584966319710097846323909917160412922744575050038669675149850286834112664429134302116768853831512019089705587527313114625560385798161802131797796715085680839961311229293194926349084340725010407207601593372851611572351995015152795037615874569201396070236091414890045843427016787904526063861558795769629845413311940332316624384276444297447738752552772017028513050965203821946054404954591271933306707829917355753162515723651033208066745766537277295959786097241100752363671744165969254811397801201390916437871176247975942995850959412128869689108205807403977885483753544154590170576698652907353374842629955056158395084522599232913476880877230825553825864697294760930840834297727011172084382840613766587907765283158286411370974502244950288329236357156014961814615887839653428329190974992252588006379126467227866695515847622909024806264865184133650307126634780707337493835522376638077320421463281117268604427813243403702324118950453865388181062046175234093487858405171702304230660517547305018192616513239936953061544208032718946866195798217665043357875066813892034599448007921409372404560560568035299193866570935613484721429207340336545463392332561467984466695009549169332725328466429023062829311612465135185828227871587651543423105507902988693571622928871630817162407674910281960399402254673803679310614323578596672558626165194281207425482790168775661423274008406858120979835436280262897836314641050704401097740688632650541416205465214442137964039716769808858739269464205322736)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305886569966500165568832003,39025822326019093788656047695176198,766335836255375443310293401360292633074156694531580423,1393956765705960642133549950447943930094089,886073374391403111043590276566798869478312111552111115,921570136329459195251736637572583845868996356291939652935067738639,21410000446362810735540029879471673371051794961,19473420942854898704821981739754004,116933333969643020759621937333248803050410658538006,14274088619341189057571037271926930844622037527,212690516020836410021160769756261556764,1305097952986920271863353293975010547155828300413772317,1236055111683270488197654453512067244204575,9411632335020900025727687879402018,330333928368538962083078478170904175141,329669314529122175530314269776662864422,19554471368832030211571950102782505,319035247173919140918604195990038225450,8478221253774535276088804908926708864953191983140383335152083206692495447940824557671263521317420,8478221264221176535629780933762649035712076668644093938419992886328819597218699064409077097538094,5199499298584370930953417957935,244594665544366500001632861019881087539,6470803559777660307767524055521265432573955217200858037577371584406071,249067055327587957991285304,319035247015451933343945585107155919417,2613613838774337763069360065053523897328187,5517645509723312949355537062510352823221080551680165651010,348932653486757012514218377358037033540,11770239292735098172728945991197003846673093949913727345230,2177940751367316266693816665352112299319887,21409940550683245781172361810811812132835304017,11240670043142655615148938080450976320584163923,16815458853089688723569809985718076696085144152,12993132388686382321796384035467195151313648074104861496367805935539109847283777675867,7293415970952355767294051039823568622133937296382381840787418670277215,164840985450638665220941043397907980897,204621425485473173642898786000565763412912027312738,92082409354674311206896744531566111779472290718308,1132574708316795968929658889488231364567654,227315350190570389049341913923781960295,26043871829302539854562700788277865,25962722379003040868005932969009770,126335341539640235218681355423222323630149104544562834795854791748228976285934277378548331,116933333969643020840979403864519125260626003796588,1154320875163365297010624036938659954205305,30506011848043778176238358954287739,673533403548472718080841923317103129172443521842946691,15421794621538114650717938894436318802508435613349955419415868133328732456779086144132,154208703670512698482867703334604907143,1393950783611576965097703382742582474416785,340167534936708154257348307765596885190658345532269320729885578743378535359126,167496358505978722265632027459172967064,14318232740326152272909852840574685522705556121,1225162750762222459611466916202882492113562,1393964742453248214738399575522564147421852,47375868754414164517534,1619384015360330498656049496585461994685447135212184223,126335341539640235218681355423222323630149104544562834795854791748228976285934277378548387,164843743828624522414027886624747856550,11463895315060291163429726699741428762838409897,37930559327922571190955,3723874771756359772853804769967,92083792000852692054268268996832419083339674165939,15421794621538114650717938894436318797758376864276884865570510773930056749730098160315,28272694240519776354527525678990191252290952956388730526702389288050926287,85141436216108161470453413581068330545047111508691,304683694895006758135669461,6277859091391188464404209551385939965498973396360602624728,281709381361361985115267802,159524722504614782244198385374002422492,51428221631775268211658338086600043237995243527874086420718304,93546453560108005466929032448054717223269059633889,29142405036985636400213564703241163381830701555748025081776125585679502529969166852844,30507170559920549075961097220825841,421299991607496999186516226744834549449802880638881693308748931840,146232362140139805980761949803211498252,370279908980934559328804843634302840717400921511791572615650976537,238730696702944466640930800892177674994903592923801874986402752839534940891038070677709629,96422560430810396070163425851520110429163866483054791709270859,112696338998654079923379406835579455436964390149068430231741324,17201147286443001844329123433718692,18905305500027971459281644912681893,1955681866176353013081424492061828052234123314495513783364213297135298206461024057527456244683,1225158100005700395479864765523309837788139,72151925790217345968204569160701612012224579923486241997462816747993329070298648102417880289752087643791173362680,625581405201161819657622747303008010897266485369829392824007808445960158014289618797817864829108712317169472692134911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 275958502517835919532309827335326449595132455412953136998228778433354008608226786821287726195755036217648887934471805988059751620352989020748670074963541638587375481905969890812383787380479138131641185117874180644541122237537592565959277261579188932900079773452166463431190488203379238777655504363431530340100559632792290845542602683440893740410891755013321549974268055046127989679883902019934744001743689775091934871875126516850982893009895480306848978426752596041298001187542410544607054944012636707603304419856205023894129577483347604685028166283581706942719327449248298995403590475364216275300708301494225932733031852634705120475034030520970570116262472179259756615922964187784656953557927459532629061600335410947965152917826635634149107351753702404815372066832087329625266227294753038019155301785544671327161479035380883701392962172659322142073198495489843632469038275279686071474109045104898826478653125057688638501845639143609002759232958722557094279173946259826051344702029608650323130967851169937045253440775909798656646574899793622562940959589386004523187925435071162992450364405552391201498295343811287488134745068732188186749795874655142314559319255772875792538519374708967386642491199689999263967664856754779217714532860456371087859696948286600874043080925866417222478366977176733190469749524032634954800601192831274257742643179698021760959899648660563449577067219822299000647337027470685852410761194093191910234860748076925123312015549024447190576415017537812640157510666077672373579470519772914607953992395880181706282631817771275258555545763449239779231126404492279803084207114948672297384844237317600351200427211127907020452608153200925332175695076499790650431916092534043606865555163179824304823601261879891905336631714475138962038267518816858094606249935906083332904808262973760989530972050951750658293873259617742422800918141373005687626060048330823922208687984046009911663290863752621956148269594277812744897544712793285950530714198583944104188801029066572733533818678658338855562593071217634140656962815115905698910181323678515172734492087026580930892586190924063403883435266840651022721885371433493456304147919208403052848663123647422836417744640694148690451515009000497448108368993809032486051769725317788732222132251465021534526617266128074842807646577828056204128884124222819300509080793048576952833803069135397986150486181452761876096456540918717696614348344455380901690377320093775632746198335423282487290745397177286788464133266074775053266956782437966394473545265857411499596476446674492800062092232606418058478266140859566604097966709844333933880336818312187290854017048948119110664146486212432412136814979182972536846905275915991512095639984489795573113952468189536928363709529869941863244616714537751880747516396235927302733951868680304426385786808497031591379493993874070767586552477671613499744652533580713714666577446994933271437785995086443158931443469301252354794033838454625175903973526859990787652281449281499915825443992566082073608020854964362674316549177398189758908828038477534742155226731162019243038523343161367848446057777698082748841596696573454470284128507995978733105607893598926)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4313961746652396606008365424324611444906189688526709102464300665644070,2765983245878511705034564538047157202691115,1075147476646562605622478860046471203671860003779060534727972153197611532824040270970164977182791696917599,23059662072136977555857764647288069954489885866,8807608128688607490461910557154671075371808945685372840050527432678562755841172084247735528282300359054468326,3557364590397824763591849870680792368375584688929108820912547944497613656505820391,72151925790217072561863971284211065449446190220815572851283955096438775848972846858292980367614038694460331140332,1238086334658776081172139713773,1043087261798070779303000135295988670750147626527447645630553608920611796929836387449963128073,53008863186806039501063783918656205065109360211727238754720575556311164178,27941653058689664312945673729969880561059914063908521896973582338844271967,1075147476746760331226419561650606504616008235756164089444860973350563657986945278546996597206403726288376,348948393607172572963913365000169498106,374185711529297472809047713623548278699617947176412667,923219658231876081165401825224909907095569200869160331747292456447]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 321149412931819218219414450351425970625075298897504308935098401480823080422250185472932124135258080586751715856032759333336009047943876747627817345606979641796187557909500495796410827989496982100146981345666186194923489914940305907563144994260622976605118743785158063793917248162688585190786341263079712226042293986283267254116503266307512459427229424028351230655382962261258379051066091621597464493497688957172659327730495234830948918649205463192583225791631574812705785734815273805046694529375005368760706814697132972179603354062210061523995475429028350079066336054420529159322154483595323664393566163752611445261370815636457224986861028994300098695220614215100715339899870710051795893972785145535991736185990633071611928463740827490294062872460206091761541039869971709329279042657832820847661061191900562762381717819741679060761069303207017557427964617974754496056983995926849076493670257390733347187131445046814983998129950172474989529627281324071380052890662269292113067871259845674606967862772668637271054324022968643702958528868706151992606830940834642081064707551457201427822871747147630295688663991592724317028615087544726757820196113424812564751414568800449846001890833088283194670418508792032455874761801053648202145127733198382627157714646727603419044532342270136639012195112155080689168277594397436970586832102893092232759280121730089408124381130465284123679557628745673788321735058257385669222091708996174168248832044181924248973066891724140553540670973085170895234776440412205716550024048900016812745598361708468300532816606530047662947228646939190018311848849386888680244775968877955463045579081286700933944371318069248389935947793225248784050144035540486770308055366201100780285331321543706268713684809676053941426100748114049713404714783540497158728937604411417216461441789843445916693968805500764362377657339218407294967310591486681735843363195730929120340395947742567899710230722741891248625393853239916789566959064845680467689648673868053389922243809188283828648955634339042987631935664171677103860015526064257479193775722076904355331467309630324530675646261948227537009403639608056056861866294203359090493801879352235176853244762540639860923818168110091373829985378826682907901668405112181995177032317874653135479397066250881422278017298301817187409895654147214443556606730118879265956554459728498188029404479447749663760961866367241731098543032196387534019993493454246312483707123060071505878146580324651279689839303765429798303190099220062352742002571105732257784913381131711365447534603955143469105508142807407635958408126897311274344046447597998709676311448051869531035638472573060324646083048434232597448065680958016672182473812344975905442999354082517056598081801049904455977155214405457944928681981610644898572211505840462989003827373470027997515004)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419359154222703137200339343394245258229949960,51427731233197440354790848313021304849165555681327938605262351,218945482863198685049659918305444986652905408127023944910144064164375938311697,6277859085909085475202971494220708675343123604847255463449,310727143599617568053798443,949370674903748725406698873091131145079601609004662504082918360825160808816176389851627759195,7743869771375245338494255948149510459763289709029091571655102509100504779324350001230009507882686,14352466747839807352159990386490494060873919150228425304727217682824646652150796800413520441747162,12332972840745764416646502760949476,7493747369409863612952449321318152696262076134,8578357880237675687762007299916135984132595980944812967588583544453873135732321974677189639120617,1399390646506503898248580027377782833030894,310727142806975237542127344,20852803128185906364835524487948019,700482399175885653210298252422379993181732085902190325,227315350279702071877889293716518905600,16020937708524718350793095716863344219761453564126298960708796987675598687205117222557116415452931,15421794621538114650717938894436318802508435613349955419415868133328732456779086145284,304686055790143162203973382,181602194801900411973984258903775483073151973828360,19472896004294431820426746929129225,15421794621538114650717938894436318797758376864276884865570510773930056749730098161418,11240517593316608688813128459157977131987281682,754342751187411048128304532858212525555540392636098330,1047162328761462983815145898953596665915917631831337169347843701701905885547079937464054425380,12677928587229173487986414861765784494454101719875469485862,50624433700900522951837996274942789230667154181703930454255400,87498473764442526726318282311585929215961162072460365940021633184634603053065891087810774148277446484,1075147476746768491306204168107622803564375522971410922452141232043811046102268131801971756902472887674831,1075147476746760334210480574787118170984741418815991594770355853946549587612119130199901757330047394490353,51428197132802719309378272785716747238751703877981714013333491,1393964076459699774683456567123281388873717,1897347488074927820481699111517621395168384209445793305153116813489115711096236031]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 167613070937649460316765263643838548137778894222619103510817135335717623043434767495401598458691491442325645693364497467472759343587661317150208144499659862429608892828403331019591735808449858091188723018234563239099874458377704716229731831682796915996865769245891239878232117621846855041651583725732156573668079709446908920189834643845697561785270086840219472432075099979781187177875780047999833746793727686354712323048600776391848927159269495138581554872022176442129499473465561164521199794480581114046523467358217181694982798394158599979800379980393601254099815525555400323980612254391872444720109328785443207625412635811247174214103173993695496570095161575247616677628883094390423735094186032078747381229648429811300395330646287329054503306579602365833051288718061708299291057091645634421366284184448177623683573511748605793998397815697188022860209646597033956753174686844190576654170903644896627381988770486670617969984186237818828729229458308211521015181723979545556359755836998765273208164872437610381075708117910567546186209680549891900597039182320529115720804830639063227204464897705840574067891066152888032035726253163189344332294722229277732951776190822377789815541571806436559973120854609194791260750821703899539201295450772604753142804948375705204970702886887722355054552579256419033881450030637638512137493790453675797574135624111984356047018192712977333918494296419374656137050688220727475104190239168825348708887815000963850362803289642750002042506625282412356077208155223439975161124344002064067614337269834759355111897257584051936112142821541087205228156563217892153411046952288058781981940055364123105292825237975622914893036883573795042599192106469580195253528685102542624707033442601081419208643220213536705378965356207738768673563589589084029146655906685905009983391376205403687151477955333930996139731680293209815838188326520319922834460344976622481968218027322645022808737597161220978547818429569030353756222721619291540850574224423842241162827532871263283276029391044179804681781470520063499186663807164237959964150209512905592960003276821171983655034435823830777142075695610824816300353117006161586374900870758030447091670135333878537525837387197723152297577066285600655319497573252256835900449140471523294651347497916276581578554820252670622613538587938516943275709584548583255155711880094347871673624005854627341890201984189050508327765888337951264782263979478532748964248263761685888314942886941804871309372357508249055657685817251501586461007708397537725653973576249378586197406766528077778799710647859469130948943798908077142048901015834004628909101757451319892821370496562757358165933681190574090764101276063977905795891278634975905768769563678931990551349716092779704757080355318730692744238355401083555476055188911313269927091495236884992560043755824851109519619094839534925686230210191766747943796686464061769472988148758075506817321052154131491769021317646737877762518397008848551984224142951271588995855630171437101246257)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [167497332061711025497335213353482364955,1268713578357651950984488909809001106810915,709460768663289475738041495536285934441391732812261737,126335341539640238089834803864898291483043546875303963252651449741289928045810616809662831,568963797081648128136068744276549900467453858190620285997322240758530465220089013775868412744577511958899,15421794621538114650717938894436318802508435613349955419415868133328732456779086145909,1377617894613785801479872467228290512955819,69453588535388801925472232682312992993413481098301170792313466604898335603487363204616745087215446461,4660951427333366295547412949069555283893760457115362628358077991884939151857996539632830033318370891947682245,69453588535388801925472232682312992993413481098301170426447435425309827543082229422867790301996624341,3179286331607538891971055364567,2562386379444414862405671077139457404996188112815207232009953823940894381201341736467441396103386468525930039797306468863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 15981147695594981975024710983736044874069064325255274480484820302332011563297164927595113239846027730465036863997466443540266395327193292257457425841064477002273723639937543002352902743344405841324990232368822316572248260617948137957755108102831438707152523302239417990511927854559413653975219168785983218353963192758646472557603599498307814652197646338105961806597174606126313396345293624443091940892110367835474361029430699181816532011114594152731868567658606855147580173442359276623920197183087053362053039445973013497875636767571004568973722850634206639072702204478400524856610734285790719870024925478816511968130833824775310367533994330015216893929259944627266098934079221764903544623149566740667361390951541663209973714452558882406628226729017433611589966235106414907065512001555949281245417723530401137953729749775229592970580901142929312768907538429693675732162778701496732066155092491950144958656005465865278912060953296692840329423481697766453899418490055313131622024200230090865603930077052471522120363741496886778717952720684861024279927036176382826008374118052334917325126854260835683599531725212587116326928736750363497787798518668661278905813399239527870505691977150834255792488721047694771717359443181564162534503085077230226953852963240224940254846607919428154909667659206804701065220192575529202137371842933253402774505898341276414981337576907841893763483494999086242374769093632656436146743859844222817999587059926494644347401332080357339566009374531710814102517259247467598787409359554005015210191288181995780020930855674384408841021743614205845637112517528159599829037338851643183471064010513182564089013780100684716581116967155647955417950935036668763954633323614361121741172306549137067561977690148938698061204408303441783579623468593533975231360272011146108387069904286807556271917784879053498075219338518024452798328421334483971047643795856075772515403252491559647105430955143287408527927141280521479314570419157980116655372919654506529566020126609278081314015976831035018765618809007482551473798468170313512548884728444965774759254705353322037711287444372591284897713646444089029121000808221819890743030640644521733327373884613775418763230245641067378091463988836441575353812639403171287100643475124885423626330336839244135760246767098451715471796186041807569715295567266147993981842338555906680077491383326108044599432255272894286468759624410386340219775169849148179400914522290582517601577594982256412057094294922763924614668707699330457544224865671228974852241600640303593340348038239836294417842971600628227442023126192508912655747511631170013151695340749610563314476173189144899256716065482959805620039359032511106163688197204683742099703567607413489655614466055131380280718581870409329899167542631589507978064566904460324199037478667323550115617123779331994550498373921867189629304087649998651027580559317)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588510943374834529233171915111426457409415995482648122549004650903204296266198389054207802059607,146525977127231042538583808618966706179886974872452,622647204156911426622259796502209390886190977064119206,1034939118256998090825561175976887240907750742112117565071624049326945884688153598499785649082,15421794621538114650717938894436318797758376864276884865570510773930056749730098162620,591068576128544781727751297693829772604416480118598028578238679499636734823742890009655716191835653106788289319381957,1075146929833856964441981820598168034196499412814979315750331860038834720095017271165827185030577086639074,1075146929833856964441981820598168034196499412815101927367318715051638364609759661777834869651207333456873,72151889098723900925546756073706669686636618617206639412518710561872931283763690802974778759850130627418264808437,370997505118509002580509302847741584197470871968112357941042757730990863162124948244460143417865416088335576247334462152918969343]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9831274000563970833557091265738260658404419815107045775057592835708782485468907207299322531299465146374162529697154645993993464088843401998376089877672745333362340203285448215707991762233496577986102423443040102409235529095761228498174183379692168779550940035589829717828583637229267837812249964663833300981318999180186514128475444041761545288888317259842876914018661359935175223595132374359941616747267813064690981473632103592116484804457739636494394057046958605903394670215757047314041425641313274204445254651333968729420495389373228289287234936242794381900674272324200389528984452535466940169687772693764747878878696347311101594485906470351485016008949069566180302578606558626085397056928317698273748729607182981671416220024137208036117500834568124502969292228137329579113769825485400172027583242134072036712335184852983154401515837102024035564870005894443198172895590876974947683472344352779085121432918108616877905414078241689166495839631373096476265737869431491855460633517844939975846857388504043224234837955282119151321703478893848430525896947557870230632273905391591418980979725450506054787436270828454218108773465524632549999299157063338325027390209020909909139109430173593377082597437820077392464679637158676068858896294178717985671717986402298271448865216429927663119259956542873632177435327752569642810504651937189628298400478966474067249784232137291130335643026673536640199692351318034414293267817246250612979323849941609152391152715017754450743430942517781956583313873519975638953771575818012853722588140639623383646305887210054700219026013704716787815184830876689505524531439743865451655402450386145082274534196503778464882594149901024143079638246053880980221213739791303021730678860768232731866950404085144338485185509016660634496200204876810088020575183302694759336813963333625266240148889768795098196649630015650154090722933919395464642900486708323586751180817644972753732628125031290640951549446283256577332615245403196384649683159023837696109573417769951460309964444790608122266100856916352604690002606298929874473820945486590231723947002043698269796868653344425622903292273690179953585147004590907398707715037997696797617478848217087024474816456098126298134390930489471753119836813247321905018613470668179089724654369935529624545900814449552973415769603783925080429452076225159200522637602366291131941187155731901056448179555775568948249802349593333207601647866313288923950228255591455744173464740721185605184115019690202183334057891669722719068210332307451627535682303235356070724011621389121573911609413239678197208688394089164453060325919965393212563469697864237333148186168910650698948066651390556911378408441878086575404256113800617085065121409894554786497898188007729685025552552580141465569920019744081315481500498916166109401627790361535004183406357927300736444)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2499167305821762278881357267500279601409139,126335341539640238089834803864898144354484484628188758445503150995344365003249786676161756,15421794621538114650717938894436318797758376864276884865570510773930056749730098162926,126335341539640238090063966703582694480872746715247857670658642895558196348955654279507183,1955680872622646283057012753516501758708358123699342696536334916569353495435436962819975785939,131243521708234492729697031970692318045133503639432815979057956820536062175470421302818701679186259432,591068275460012142865620887419443926254823403641472033995764208969421810263059640567643927020190779057877562679209471]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22788136532339505112142531761585146720017553869214439752836574265348301084392365433414140844623182428998864287397924859939321924859470612718186544764317862337354323176438701666774640296368708086715083283662333941127257960942645873841701635348532838828945470069251220569615819726911832391620150639293836017431963879504849059890634960981609299190151690364781091967018952010984449199199041430775010644544601017796310432379555854183696388263453022152278098039143733206558923489153066397036896812114944805269913647307654943731840067709600470910417737858580630820270327143797503142412190849851367156162828158149943183589140295433530594476200397533591359980808675464695983734896970872061966540204532066140873929164690393092500129419708732262418850564486457008821579378766570735652682097262431826575346082140961215858025838625054925158067656067314597770137047760890965641511087731470377856737510322842333235865005140621585321814190114762049003667026100407182997738138953350711184359506294512950304617225577027653765708453639984673805146486837535137435702464957571439482106883732689750991800394727669207476828500900781122766738165665588493880995634911619064653776880917680574812764770988777921138839710293497655316957847345853775396961813586128535467965232961820650431376294333741992996958281734994605181317178429607388688646403968444892169631954299629059731779568603251032643932912188942745832395053690360576680231662143341175786774100152371204501493383925496809391550547387428395440851892196874698919355842996712302979488205020891618609142805920436163200415655837996157849123962367176642754993563889842140947828748667049566258588144033263844882934562814126988654500960243352168505289898356233748115916741587682826794179212121939402505241819463288368150889045061897126995546647432898504965979827026649786186658267720057097915803568596289404867200019612967851867857850978750840693811373203813120158594214990190902061560057237176251532897029964878157165742472464742016135962925354744527699599020947684066828032572154841872871254462454304391247790641644644109117121352442977564727181662749494905596530167842592054841663362008154449040059441777632634994302796538931156715069963425436871068311012029263517739835934575586709611824088008262950099402898482731227179669230558001838489631353904061806492518532301429057282823252390269238515454808615400577390061020789938292398768651060335378032390516878993865534274793702439565122401811631455103152690900673019867269312778393405644282682448781342953473339245768038279065092325824371740454848871240639653697748735040663220079297601612742330694220064691592549695350752510530074107629798965384673251143311049921027821706350670544544002349759302061159611301541860037246185598436177231306376838185149929758554931583160028575117712051181999272568756357104847113608429727487398849705770505581351630427149089823561030726719172614104228106664313141088673093780)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15421794621538115001200537581164324262022031814964448052429583858932449527873837051493,329669071140176703842412333810634567370,3383789278758423134520072520550582082619012688731065929950341917421269,19797880099580583540143125543137044,41216391921710319635653171937390422,20446887501169835158788653668380507,568964344695332603041869476796940532410378573326066185032285465901138999881249725314774758869314914332671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 45897248509721290459315077079067627394663188067159389864935090396046736757482881164663717553309688737553556446089869028589052878527557303597538806197587817984595583181880829194917455749478941256166137837457017384611149176377270701153819614754830901809411752228915670873697053791706879249315894075445509915792499520841449836314831117474079918440315411971100028892042919349079098192634810144887142857999256445818596814730698719315372610005487622537459131693694900349581648169364526325447345412055808916667596644392587575297840585608262449452603189122815484056904508197496931428377111553426339000243874217436234170390414558353738951555325685932194082894045107464412485404972585122289851615569664879551295855257148288196926289240315846317792336662121458047928945826172238502260097805185160762462863334160334607174579668077164119543134920786138333498415054487131077369457351126936324031870982874494346417123412081214234666008106202366492380501479520923677984974167264414554093731816422568566585801117929414519194998243651592216245532432274364990295176615366590965898698334540934878896471334675932829960463939266941919467983092256061595260048844513396504837989850946084680055364483522387079325464616175006069461488638671105390945284241745981717376672532818889037867771497941414872256633965954119807888742230245856824017961309074767921341784737584056660255586629487359828959230455956880110379556667953112209135384586631323914690845920916128263983404625920050199243000200025931105594946292968472415392903938920770276946772227755855079733474352205892250865495928908824388304316778374435817405803493501490502566803489154072482543214239338402497667069705356133011072562106776159104904806772411828080295177059976885598954276347417535518138728464168177175717232871325110471254045825289738732472088603895544892323477032377635397410202878064027243462081678693723890272448335339353277728685719695276391588741004878997750879822542929016909841100101372983807017417193837766903662872602046916383218768791088390172212534882397798591627614553825120540595130904199422104072334225124644823103182937021346362778405784623234285897717082242774391399161448199288102148483321956539741276586032889815045118911690786020796481526718518990672894886365152295536920360346636528872827673816831074852747174512156262534573987828561600950704041594918067581652982268194121495572199990862467266594814485315469792713390488742150679900589077379226092759813943752966516943441879243735821832194933382896617494293084812711885828188353567555603121106590136859251588670257021832520926686069278009070370108998421663694400807366786233518996536746262078538255370926432924969472762104950311593492984463159738229318502679149588177211065370625166994224744242020650484918497769025833386759901693398129158685797181437120077117312252747867364523405910017511795031136317147258409487987263341452863648450694867298797566592063933590324921311211555252)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [128622671163998638201199328809140575070896821743634,2416733410593332912086616518679,11195665625187754118371030811754408379378937885,3486190284213278512113425330208,10794834846150292915297037800674564365531328546,85508105368150104151647735891403807691071281016869,22433420678802275151910,50421972644017510345706665352103538885886387275563511517917232,3383790924262980455726114675519764639969537495432521604219412097904690,2060145019929749903983484874803,28337225423931683942453,1165254444261573980250573286358040473251901,4179560028158991884237173534782,3486192702064917745756935860290,3486193907448908474843516645464,19148902452073750031044638491127898,22717804196364962093129069918531677,1137487099211262991619707323668681674467907830341546080,28558900526089675518200334020030562,4575714142751846661379248828534,8921354427547468002462916984370281288921886841,22717804208456286324611613645647999,4536115777825301100790985175170,112691631100516811390105610326378909613065896205696038297153685,28558900526089675608296528441421974,4575714141275981034693186760858,30506001937267399659755852475969691,38944613459446990122823533520859295,37930847710032398233760,22717804208451710937560003375280291,28558890586300848794970707833958565,114991852444682696101605551659280511142,111664969451346602733853707320028311719,111664969362211293570641409997950693544,13630809298354608466457516122058921,13630977667871357835091935800897706,111663589682979597731729806091509870764,942013256606609000170580401439790025945261,13630809283846317967368470204559534,11062503686205093290140650945922930095686758584,35569592367023072587963,289791906470754029510015992413751488706,18255882127613418893479757279244485,2109692846564936687389403361479,36750328120520745791688,33208120787447073845449,30506001937267399876005604162711754,126335341539611287196372026374366430883896932567599517299688579713893320037444513767207115,1034939117892554950262369145960740300287100294888985443752817395466130087155548369979810361548,34888101789465955160890588653891809,2346725458793921752337625438934867020099810,3486192702655213575921348292835,3486192700884326144845229863140,1679236159914102877606296427276954150971231876464259301,79660492936467883474770346387822556013440562475239,33207904783974449819886,46205059995704975445822549633510874483399471541541471915716849,4991683760158766779976407331058,337644682583045319678876023686871757043,111663589851351534103787265616612208884,41216322563213474194442350834069750,37930991930773590356216,37484279964357293240301525219717369,337644682454299560315707180920108331258,28558900489820129916229593095516411,126335341539640237206411271475706126691394796503844705338909501303480448985007516163354877,37930847780401142411518,2535534551182082512453469057283,2535534550148938741340634198276,2466267937864200616824158138630,20771653644047997377359677001150727,1911600680795654940527782637834,30506001942105611911585577055334675,4575714140095263176828780523796,40891804018022546079762975434584341,28558890620151509451813686522523928,34887557075295159682549690362442010,28558900526089675482175947128746267,227080377210882603154325879408749030016918098858214135973311697112539819258148,30506001937268728167677502061064485,27894738026043368124710,36159455849409736716583,431060048281340003435027335067329630413488736492958002,751366040181198355249445651310438463997031452672373045,1030068882744613087672879591736,37930991895589218267449,1030072509964793883887432642874,41216391910833382162625612026065211,37045007525994258084156,41216273064960471637612154258567485,10385851542738602906417452183826751,41216243335055682440810580035612992,364228836791055485127356282627592663361,337644682533533763769576553964515209538,337644682583064668247518231704147439939,37044431065241954660676,14036685339096487350910137165001029,114988526060193936835862850669652848966,2765985239882804286623818176166197327409480,37045439871558485651786,353584951580955029456525739236210094411,1267729188228734577747379728717,1238057314683000550357629251919,114988526218650262012145631227605004624,319035490404367171112593846004146090322,2386981745434548960166161264979,1198443233426012505543415476566,38944613459446695713587870778896727,14036685310082267680159035093004632,114988526218650261864391506063652401498,114988607486937960871035792641359458652,1257825667914451535548186734941,10304583255039596262130874476769630,41216391873348564340362195088552287,10304662483201372620683320763199840,2228529045707235120633845756258,942013257174427361569105368076658053525859,942013257093297723154498686380869048381796,38944692687609210086011855379738981,9991937232294204471963973874873670310354858342,10304107873974219282118315428327783,2069031779243344498142536712199611286663528,14036695228109691816591184771002729,7716972602108294948081653238958193228483146090,8438324291071239033574798873866603,334985658634503497718475150456691208556,1851285632130309276821524684123872390918509,7716972602109025501088857538793952302015459694,1652313475330600960702426500729174214061234527316586864,86378756148799635201419131508463724270895444861961676188299634,1951119243186930360582760837498,13631284714477801017453615199596923,9817805439059803696941851830956413,7716972602108295027333994860072778745585971585,10304662483201372620676722619691396,10385831774387733035052035771838854,10304662530355678051965987264770440,2466267937864038469641897095561,2466248595050924635571075264906,2228525420406020251993724531083,10304424798713829827670540131348876,1257825667914451500360324919694,2060145019929479681378708107664,16876678292701649848690133898375569,2060145019929515718971820093843,1426200023318577680278092362132,18256218883579111580248712480829845,16795825970994305611471315230273942,2060145017715870166034166362519,16877015030530797631132329203741080,1426202437480633859230027493787,19554293098212818487381336563134877,16308800550079037912151171608883614,942013258472501593130725300958664130671007,1426224202425265783218413089184,1643317930611963155376500246694323557773576076014399905,137589296963945671945693783565447836066,16795825970994305251183345040634275,1426200023318937977042495975845,16795825970994305341248740518277542,26284883423238343349411416702101972128812140480367255396667895390619054503,24076095422844259159164755619271835521729993393677045676424004376371671470,19553986086660648848836117639213489,92811854137237392914021373687980541631935842011524664400425397,1132597306490917369377124113785454716268983,41216391910833381586024113912787384,1198462580961925168049989202361,1733325222779563420268831977914,10142403264406796920968889223459260,14199400206876739002634748776001982,11683460267736217798799774760448449,170160738040769533662959641604422939077,751366040181198355249445651310438463997038049742139846,20771574470293638699949872411947463,2535592586410618537686426300872,2535592586705838500459817054665,2387036154918914060811007275466,2535592586705838553236375187915,2535592586704703454788411044300,2535592582129947014878112362958,20771574467875787366965415567274447,19554580369215722666703167251132880,2535592585819259739250352566737,2466267939044846263118873604562,2387028897083324850227645100499,9321347339181199526631239275883760010841717805563738324580561075523629118728001223924686129217798160173347284,2535592585377042346230762025429,1312283014090218242402393209221014054515158,170160738001194142165819378025284350423,20771574463039050170118827137413592,20771574470294228869703456376074713,19554293119973778622510648705790426,20771574463035508359166318118285787,2466267939044485913588917711324,2387036154327915611930659238365,20203667001391391351618618278916574,2387028899739619906485035315679,19554540746671098885137655751356896,19554540746672131920820181995729377,20203666994134294659068690996769250,2466267944062630871569598624227,20771574454573913101669821623939556,20203666985671666329799298587931109,20771574467872097117430748182852071,25828054105458511294952,164837902494640539059783265785561788906,2341268975275056402517109381947761908888043,720780414356115682753760423650793365893505184777759558254027452909,1287150714129507307827915792908396617028699909729661422,923230103500860143901008988888897334812510116872561195874096099826,10544335656992455400539318451132689690107815263508743336438,2050240292607766218680700514808,11683450402905071752510227998159357,1225154774826340323530076837660871300231679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 264305767815593627341822015179906624431530280038733963586269035601634368088137543368952519287467967030646578092224512635230882402161377616502180143084023200594738037434900460134576686715733180303885997856767238481353103015621484490859926657842237026515738905223665270079796483561418195100247431890568108260066762682518994463461050413470360726857772748126605196967311465590399046597419233300087572506061186726817246287897701165517665991893071478939155022090652352682749119897126210766818043950943117515243480019269219090439900413358140826259089090872345077854917893944964503405855683139211700920301247992317091230345996308055896709873529103996137766492662755714290486875247371490699519321907028877335662587747195589700892792885266825305885065768525518339627649852458877029419861608845232183660479851878387652491601002221466400010000765479428290523114907800073490732009639941698659912724181416318954848414146563856601069872569688771981884622221729532689178163205582917852368572140551402899258670596977550178151427674049074443503730284277759781356406677396850320841372525938648436251872947355419745445542315511638672658602777222902455142585716960845968502141659728359223570878310926171180932160785248967363317689627348718208315360561309668780825009416437377528473986105965046964456251381897848505484729662645814222664818172254641708960160987554918630147458674501043349747681112169799053460978646042908819305504408552054120604105562244933753327459200890790395214131308351546207245312872101338495631503519556136423017979534937290882536367937933859264655273254899127757604795861457753274166739267797212073883815408247970440686400928886091601191258281105205383521138255838005022947580870581496726090690391864954617196680318692033709941209138128327857461741913203880220954606451653655491318588739366181201387784791161180292573974910454823428308038901671816146172282385207305386720207608684705237328909800118515739224446854353166982197509998611680215207456601052868041456664161784722014074999424392490805275264580534221257261181256676795396457352217923223845624602631987458490001738327013305957936746413790303172360015177917048137568718748253675357602132092810238280533466903287457871332462325056621211281436011328303065252797710822742481687528979310024362435568729750625103190482617158717357442564472824438182315934135457161443893925940414577741582528929596398080474921142452570753528823385744356323535775613089347786048328934624791166563047848066012349804627139512768159641735826459033873156959461459556102729588897149627704081155252686108584119784724535245895601446635480238403199575731549420508177895240161425735427873510922276483568390545356436618657985469113286958648736952899078532532854962552955531129012273945164997135693439453152838964112580858804712332551192938124490881567416998663479672152067906873664445549127690340316569112434226812872609736967609713662124488146374480252131797056010022643325434070664168559182464452917240550766363920113349700622031266487291197838734719555399762061401938420263398436961889710758034039551426993968189035198661234056367434770837645492430730405165674681096638905375214586625230953406321193120412125668186286591904495534711700609605507875223776085304102010383252569262447407907848858330053800061622402420478033238323117440491595294180226254487541985190752237569670234275415333255455651418806139059987692368222284558913445679071914810082967580507493228887318525381724746349183209080449746932247687261262460524838416937848221347476964476099298052751729154849927423916865366946473099841941740016842202585840040924903344845582944946215231154359830438219153624181655069619546496339540817475357920225129253012382972102406272671117138243388024551076029905773090700111500642669425853410094171812394642335317998964584805706678521528908628743570038682609338283739980657274582508106727904985671687324857338729292357753683980853515286202120991317530534793604759963660052445670799488328835621781389648137095880496759252153399438977585925664464316548664892319747977519353838144534936909379766615463563299643257643159519717088092044583588241034021813235064257260375730099841401887387374802457217482219183356916562887268549048283226684821439772338469085975084193163513829972649659366570447114735246)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535592577407544294304238907906,20771574467876229782585015058149901,18255901968509283989812306585858574,299840464750482204119577104,26861486056367815701010,112692047990190126392552233794576603898303398803578997537518102,1034939117892362270416074623401059714402622960559644806337621388951838025093640233460812591639,2109658992509538397338682896920,30845568350569387110938,14199400225018742864237818748088860,1505452361840152808872506143645,15239647193475800262346259546497129732629504632957889924442608858845648965046942938047,10259578825830626342927351248776766539474514880,1733325219237788558116598068161,4526143335603975200172942144451,5787373706577590111326227486473867693196790427985048613830,20203666992920646454956793667367880,142242973697415079929322840031750829002,151202084418974632260832264944424114184732307946652412026497337321950305360013241546654401934180070350,1860302161370766509266181518911873797105365566410424133777096115702240868086952913,164843095663143071054422709083203908563,15239647193475799601824274187536766634810610339950370274152653482204419116174657303514,19554540746667261926233761047491566,160191122315273628791132846360252494835,126335341695279282907311558115498155598431153073310473844360917001171979016691418369471481,9321347339181433207251296991319292077417091125870785553842443636986276797551508511298334290701103553379939322,126335341695279282907068915303480030152145557478707864803868487699801290003999529566843899,170160738001186884773942685214421136380,86378829885182128070680641194972921726107462535010266915288063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 118479804463110316076767168649712393775884579131192512065779416579925515178027929931339147934515466097028396288570356331422477147362726946937542748301306349650488254737848400577576858922803046705956781921876106684108272109076393410479604188348911173831698553102268171846360846991989695909697642417769915553473509960635977821485229394624257952027413114134428858020090159130387298554212964145396919663122030537765925263173672657638742978907484587885537367653605666860362716575858024286229453943584725696452182220221210259268259907217547285886647475392335829397786767145576798504750646155368681400364669270416293456841183004060078199930207627642397331075308973102875238893562582095274893284862993121536385340446371088638162057553586986543070599943061761249862719822135866592110427798140060020331477003919311715023439901070107340439640917916620906728864116589277553025190106433706437074557290492278281507523313031527545014333395043766109332549969761901886797581762831311859726432438987564675779706221650585877814863036563289464863749280589742541969874794869889306719472494627834567870738993780726610190053882594339980911128739567202750772760749421636649999766271349795051876675994346354140689268725094985763816151570293647747048580699289832411554057238191238737769689623879927100399820801943568305598499958139185233129986408579091415277060324499969623180043410069012931802259592679543390027109382397042484909682466672186099043551829024411915970472083259013918754258510594612188838940463451177925719117751114756299871028008827670099584175568663654488763799099158847389168165667887955753931154681756504986173343197666060735597533911065538175363823351373139453182768374559931400408433656247812710298631785922524034623739586726117534712381058943010331844136361821937282759941861994166973019023875410518405969446462786241781634981364469124727469677570275097438987078609463130976248254647626545278949721692609328095337824805424943188223081307741486933856094619215212555663850708627026527274752506334192922823106210689004363222663753440036536078966363368468309105823004980386076418982644528039933806838425439966522605420198051827250145898124415175317208333430441075955322150493502759622298420142812564571193604300119946034590877786006814275750477760209050691063887402867202858098067375682978813966858086134080559249920500136171327977456921962828515184305769581535199029943746625232471116071548194309241989810589518826466576011833875966712860434154094986844287431665000969935656882815296718930745305413310741723001781823118795043438237013983944809292709331976619528731474796780036744315218428604011298112415184086584796807628195584408007160063802039102925715410509681629951339837896163938145579763250772593348982246055648180449986409450245393708383824300829936655959845146590042913876587823576104133430627488518230668150662229936736948378345601588787779035211854635547180090638372952705990216159214814328437902333715635331137290062710365128334378676930198846134618499476157948137315875515292519184934264987467819937063258)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [17363644250171410975505425225266378,1882543290307995027701720589224925927157130084294771468948287650216394310130185532,244598073593372023905372408253867406654,36601619232219684713818,67443710553188626707808,36750256177261958509921,21400691394986346394978,21400691390588299883875,33207904660844985300325,31731984843626957616487,35569087902278197294440,303082807254493336109248948334871819627,14280529863433349509904810734269804,35569087750545592661357,19554580369210999795603806972654959,319035490642062547105465769151024444784,15421794621538114650717938894436318797758376864276884865570542206149264959444210529649,6972804756407366298735789646738558900676230098033425378914093851202803279082740769813627273786554236773971314,37484250257423126678812404535113076,116321486494753588722697696041310467445,14199400200840226471945235253966199,170160738001155452405773418623985628537,37484250245332836546002634721047930,20771574470294228725544260723127675,334985658634503497718150761527189812604,38944692687609209239255948248855933,38944613459446694974918353094292864,2938976490640323039742801809790119635347019339537619496764401233966465,92811854137237392914021373682949919697792279595644591253370243,3033281998106133222024654631351351120650236661519313594189922494330246,1350394639672467952232143249198882908386696,26284910361791844684648163301733635637717978345943776385824425244841489801,307070978049380677651924270006728766858,227086119719985667322990739965739760330368226195652766988561233650895678977535]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3465253436808901774035467687540954139341208114695433529480804396399507326151329987731442153120018456001014136118243441638700454726173178948965279792402380452186719020385881717143002316122530308832070812939676960192365478143031087656245914302628093434411701794956886653961870308465649035359604492246042941498854059301000805235579318878266914504628015697279078398544642948461084524329615828901140536541423235988679538404216060181884802738926894423533275930003606014676068075690344792467884492111860550378905772517756955132799380449581567305643840337391078417360138930814743612888964330970496574016301698854115417867179845038719701007268884525672487819803714382475005237825625788533394297326791978704229586965364886945583070849174733862212933420671248301912990390564316653383769614328950972840683229124524880881941542553476093963792172226005380134326341033532547233997979604013016353506324410512977850937992223528482631352844109441989962118788939062475313634378632532725817787094017942613533400353417490627932348769463359149707539172326762111377327497688131633152163986354482996758651783128159673395231385257516434945482400078446669143895165317222772308756621688433578224077549616540865895191430350425798030654705305603581417638869353071619239952941341466967083933940937534219744019846404025573642034562692804890364290348931987183466841759343066312282671623930393634572224159781267900184985297186675363876701147930478263161937003298710167569429662190478429483586527324951309914010812763859515610673097821197025956892430701705803633209234529977475296420150528607516127475179002375784544601375007497729273013444873767360560728242018614670362276909358544123823761347234393004993217641232615782617876705005022255013565087303450107664073188194005644940073180986423818931104288021966470678836852911831786304584128917529083480021372471817052425333784459549700194132378508202703611632239199514586564341287011390241663468089281146313350959758077204656968018692269783915131900568225593312292002274524903156188211464152136363926245046637641510884609737296413003737577127254152074140909981652406377278450252603749786369350321528050866789052210378284438549508623462260063490408708095068435803055797988876113084497703993449858759398863939348879319192663573196282297999681272592026541025572365749775320760631399894248376533781995228690553297777349395190255796874747593614788239044212988019194355672034823299583696070435106471784794992546848402708296760221161097653537664655362889160734507871011139048221402107025089187722881597079043642864141496724635499170061002620096760442117958275525624912319679241176503296414703908921533057163798015477037771623116003398688700958078467697222970961368592182368183531726822856653920564576943717231106326647123732281136097408632922265873187844057593275577206389229312108014315144095307965785701573503639973723358286905772091201867869549255803149200494092418487236700293919119128560161448002695069176012105812322759139442571971066589416127013132821590460655019632384109)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2545496090194601066081091696477,1882543288761397247220623411444160606792061087545336277587145977494551358251055051,10304662483201372620676716714047438,1034939119167624095154595546361033933804634205383295699354297331722282727246897697156273125364,1901693513631441251749557549045,15543211447205754902378904736295051342626480235997542832106017966764727026671228663807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2779652831581875525948125072022227781988979805005559637937767542207738836499787095478209647437655857198356639691156740228015608451832641794986280777002051746546223391618901941514923900060144394193717244474576483591911085168629348002135474166761937761897632001322703817468584052823263856258086035084084150542007590363566644037462153671802598175127484783479592875309271456452915314681599387742190754502022585254167641806171047687584796592818055178433761999099296898843052053489781589761727632050390864388339713564789804592204203313789025189138499434669530534770374695574288515585023155066421603652542555220696894612755863201852606472702241430337469447330081311478789716049431242089013019493844807391789833349887111878196905710658160757099244752900238648481117496816384553731088212417527893308336086623697589318294555949502042222961892183003134556164353343775514729733067398521364846070805902098576465479580120041169950189206606197088967469240488885202571738700554337308222906476499267845669920378635716621973122013481548842151645059859500730378850542935635132512170040202631174281895153922764704170209054825750541107984377553498486025156614752379524538248086266126109127928837345383539511394908121511628806769723700301768853018525942767194353930479829907873835523459339859997272258050738305357466261692877017258837081815901615172360062762015701830502084606324690893641877597065461108816935560289958440834249828191573951896798432138917198577846531408015266780718397650541617767097026457948472704238300799471370972070920983710075499777907633197574910520166568352681773372918269491992112114952499165504270699114875141312737558770858292195239307565421514742296321472142374126962050916447694623489485971361029181096745380493719398068191071654739429471743165975693503256836440171651029036251580110505755893426166259460501622452021827551508750184632873001999723055594076146589890807668667895295707937660989377571119509249360303445218137404820134507040090448852400633042938043199598012046642347726291602046328070471496699851483201324648983014162195660794390301166625481943395425131918030316109271518649008247422809901502886263720105971059573432942305061900632379216478889900593967647626136388413425648930052478123448034231427181019593773443497934260285597341709375438121480115497013784125143270180644637160461148101610491924555281826770833369285363783215130577087848552279167721531660594846207274807450505493527821733489599450170821138687614395152574252441920342111006286999633528366968539645964639939888139098153490386702153071100363708002370130772215279908413518630394024681558754391838544260608743307318510846964193163324992170466925385982458441861271622026704965006306561438575870863019969675191585270646387873224116218727684294077467203192223238956163109002031905876906598215357625793096409514365566498960808136998363733734531672514513100092563737019898208053773843614965653015310227218667831502756450277471080346583062049394733957148750433054910483436115880232742)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28052081000228269161511579372238303410351193549987355174924973262988491060]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 309 s20 14336 (Replay.Compact.unpack 309 14336 1141903229265913291295663759124545619195518646628387568377622492347090438950767518394218598212193696470018669185334779700692809028009037454511193097308874941784311850826995672817078462002756169863808952741695051641837812920236206735437543382675922652677797113693123856390389916136396508523812660567794379594732356510124815783227286247123712114855638801200937359513548778784178688523337781742633738323397794737716587995539346953447205071696739533798135156165942139738029824290645709967616219355371068135149532190787930974338081171493610250954350056486937953372448328869233547910465372498327905986573324104382476375751079059203146795419268874887792169278658352218651063215554700436730009927064566869447165232107672936433243870842049583345471090791730915650874875862558606253091838200547254143889418467950586856645228467313296369774810203276801094501407559713962502226041334380862371482750142937606446511330761463933404900514648700960062577468872959282971178832563180967868441219825009279045183744843637285662994449196838892958594341125655152188315904151234215353776278759045272464019332370420956236527116054361484046696055014416789562586527640155771707435244075373739618285388051220768753183405008266053572333729585488590670314941827196786630763717877456193447326181901581627287945802884208465170004891158712570646373273864608958227811638278989360212884632688986439147848939203719823188303759032228663054230413089820484064601317485903566158524048542692196128769690061628200626869321628959840707521711156836563133632397597868063166694794436245244990163215265017309569081058493037066510645672675192005728355249741086030820838954585113137195295929762931395073048504149024916835738838707452253590437052053604627723624392941534271584301924639058886686557254504872160918935174693856)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518128332459930224356354677238379592989006081959657480 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14644
  rw [show get s21 14644 = 32566525313674753300084518128332459930224356354677238379592989006081959657480 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518128332459930224356354677238379592989006081959657480)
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
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518128332459930224356354677238379592989006081959657480 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518128332459930224356354677238379592989006081959657480 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=111 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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

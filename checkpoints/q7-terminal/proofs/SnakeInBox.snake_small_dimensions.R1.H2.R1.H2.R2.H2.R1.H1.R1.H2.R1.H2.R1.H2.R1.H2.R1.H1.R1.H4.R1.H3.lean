import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 44535120011273) (.fork (leaf 57729259741193) (leaf 14844279480323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831881) (.fork (leaf 79716807745551) (leaf 44532435656713)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 688339998553290462583100424198) (leaf 4260119))))) (.fork (.fork (.fork (leaf 84114854322197) (leaf 84116465000473)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4325657) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732817) (leaf 53328528777233)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4260129) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4260137)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307581975)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558569)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4227385) (leaf 4325689))))) (.fork (.fork (.fork (leaf 4358457) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4325695) (leaf 4358463)) (.fork (leaf 4374847) (.fork (leaf 35738356228129) (leaf 70922862583865)))) (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4391237) (leaf 47834058006599)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 48933166964745) (.fork (leaf 57729796874309) (leaf 48933166948361)))) (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (.fork (leaf 4276553) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 59928820162635) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4292941))) (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 44535523156041) (leaf 53331750412365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750395977)))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4391251) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 4227413) (leaf 52232641470535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 53332690018391) (leaf 4260183)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4325721)) (.fork (leaf 52233044189211) (.fork (leaf 52232909905947) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460546078)) (.fork (leaf 4260191) (leaf 70925010329689))) (.fork (.fork (leaf 53332555735073) (leaf 70925010214945)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751228515)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4391271) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4309353) (leaf 4391273)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069)))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 4391285)))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137996964618299)))) (.fork (.fork (leaf 137996964552763) (leaf 70926889558109)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4268551)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 950815326183454880137596502080) (leaf 950815326183454880137596502112)) (.fork (leaf 4227457) (.fork (leaf 4260225) (leaf 4292993))))) (.fork (.fork (.fork (leaf 4358529) (leaf 4391297)) (.fork (leaf 74225961426947) (.fork (leaf 76424984682499) (leaf 107211310260227)))) (.fork (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 965653078595662189055595044870) (leaf 4456839)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 4456841) (leaf 4571529)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4571535))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4506001) (leaf 4538769)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 88520954929301)) (.fork (leaf 88520954912905) (.fork (leaf 101715094347801) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (leaf 86322065793051)) (.fork (leaf 102814874558491) (.fork (leaf 87421577420827) (leaf 102815008776219)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4571553) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4571559) (leaf 1054795642494563965795006758954)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 103915460059181)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (leaf 131405666967751) (leaf 131405532717255)) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470319253) (leaf 121510330671189)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178595087991454503742496538716)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 4440541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4538847) (leaf 4587999)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 129207851311203))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 141303956283609)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138004481400955) (leaf 1252872095844639916863203786938)) (.fork (leaf 4588027) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 137998977949721)))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1335307))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 1597451)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 131951059927056)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878)))) (.fork (.fork (leaf 98967723868206) (leaf 116559910174766)) (.fork (leaf 139649654702126) (.fork (leaf 116560312827956) (leaf 139650057355316)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 123158724870216)))) (.fork (.fork (leaf 131954818023496) (leaf 139651399532616)) (.fork (leaf 139651667968076) (.fork (leaf 139651802185806) (leaf 117661971955796)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 31 0 62 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩,⟨(jointC h 37 0 62 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 139652204838996) (.fork (leaf 123159664394326) (leaf 131955757547606)))) (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 139653010145376) (.fork (leaf 138554572243056) (leaf 139654083887216))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2727947)) (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3121163)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 62 0 (by decide)),⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 62 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (leaf 3514507))) (.fork (.fork (leaf 3596427) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3940491) (leaf 4071563))))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 23690608656) (leaf 33354285072)))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2744483) (.fork (leaf 2891811) (leaf 3121187)))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 20738064430)))) (.fork (.fork (leaf 23690854446) (leaf 32280789038)) (.fork (leaf 33891401774) (.fork (leaf 19932807220) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩,⟨(endpointC h 16 1 38 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 17516986432)) (.fork (leaf 22348824640) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2302019)))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2728003) (leaf 2891843)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 23691165780)) (.fork (leaf 27449262164) (.fork (leaf 29462528084) (leaf 30133616724)))) (.fork (.fork (leaf 33891713108) (leaf 33891729494)) (.fork (leaf 34160164950) (.fork (leaf 33891811424) (leaf 20738605168)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020306544) (leaf 27449491568)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 32281329776)))) (.fork (.fork (leaf 33891942512) (leaf 30133944444)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 18322800766))))) (.fork (.fork (.fork (leaf 19128107134) (leaf 19933413502)) (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 13 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩,⟨(endpointC h 62 0 37 0 (by decide)),⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 25570558078) (.fork (leaf 26241646718) (leaf 26912735358)))) (.fork (.fork (leaf 27449606270) (leaf 28791783550)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 29462872190))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 61 0 (by decide)),⟨(endpointC h 62 0 2 1 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩,⟨(endpointC h 62 0 22 1 (by decide)),⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 35 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 44535120011273) (.fork (leaf 57729259741193) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 18143082831881) (.fork (leaf 79716807745551) (leaf 44532435656713)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 688339998553290462583100424198) (leaf 4260119))))) (.fork (.fork (.fork (leaf 84114854322197) (leaf 84116465000473)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4325657) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))) (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4325661) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732817) (leaf 53328528777233))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4260129) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4260137)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 58827026571307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558)))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4358451)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 35737953558569)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542185) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4227385) (leaf 4325689))))) (.fork (.fork (.fork (leaf 4358457) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 787387293610796814962434359326) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4325695) (leaf 4358463)) (.fork (leaf 4374847) (.fork (leaf 35738356228129) (leaf 70922862583865)))) (.fork (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4391237) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4260167) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 48933166964745) (.fork (leaf 57729796874309) (leaf 48933166948361)))) (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))))) (.fork (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 53332287299657) (.fork (leaf 4276553) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (.fork (leaf 59928820162635) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4292941))) (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 44535523156041) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750412305) (leaf 53331750395977)))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4391251) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 4227413) (leaf 52232641470535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 53332690018391) (leaf 4260183)) (.fork (leaf 53332287348821) (.fork (leaf 48934106603593) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 53332287332425)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4325721)) (.fork (leaf 52233044189211) (.fork (leaf 52232909905947) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605901)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 53332690001951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460546078)) (.fork (leaf 4260191) (leaf 70925010329689))) (.fork (.fork (leaf 53332555735073) (leaf 70925010214945)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (.fork (leaf 4227425) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751228515)))))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4391271) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 891386950410734484999266664520) (.fork (leaf 4309353) (leaf 4391273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069)))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 63228563054643)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 4391285)))) (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137996964618299)))) (.fork (.fork (leaf 137996964552763) (leaf 70926889558109)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4268551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391293) (leaf 4235779)) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 950815326183454880137596502080) (leaf 950815326183454880137596502112)) (.fork (leaf 4227457) (.fork (leaf 4260225) (leaf 4292993))))) (.fork (.fork (.fork (leaf 4358529) (leaf 4391297)) (.fork (leaf 74225961426947) (.fork (leaf 76424984682499) (leaf 107211310260227)))) (.fork (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 965653078595662189055595044870) (leaf 4456839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137))))) (.fork (.fork (.fork (leaf 4456841) (leaf 4571529)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4505999) (leaf 4571535))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (.fork (leaf 4571541) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 88520954929301)) (.fork (leaf 88520954912905) (.fork (leaf 101715094347801) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (leaf 86322065793051)) (.fork (leaf 102814874558491) (.fork (leaf 87421577420827) (leaf 102815008776219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4571553) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4571559) (leaf 1054795642494563965795006758954))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 103915460059181)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)))))) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))))) (.fork (.fork (.fork (leaf 136905775063223) (leaf 4522423)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111747289221)))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 114912724066501) (.fork (leaf 121510330736837) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906181) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 136904835801289) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)))) (.fork (.fork (leaf 131405666967751) (leaf 131405532717255)) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470319253) (leaf 121510330671189)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 136905775325399) (leaf 4407767)))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715)))) (.fork (.fork (leaf 121510733455565) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178595087991454503742496538716)) (.fork (leaf 141304224555229) (.fork (leaf 4424157) (leaf 4440541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 122610245099727) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4538847) (leaf 4587999)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 129207851311203))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 132507192074417) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 141303956300021)) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 141303956283609)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138004481400955) (leaf 1252872095844639916863203786938)) (.fork (leaf 4588027) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 137998977949721)))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1335307))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 1597451)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 131951059927056)) (.fork (leaf 139647641436176) (.fork (leaf 17046855806) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878)))) (.fork (.fork (leaf 98967723868206) (leaf 116559910174766)) (.fork (leaf 139649654702126) (.fork (leaf 116560312827956) (leaf 139650057355316))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 123158187999296))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 123158724870216)))) (.fork (.fork (leaf 131954818023496) (leaf 139651399532616)) (.fork (leaf 139651667968076) (.fork (leaf 139651802185806) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 139652204838996) (.fork (leaf 123159664394326) (leaf 131955757547606)))) (.fork (.fork (leaf 139652339056726) (leaf 131956428636256)) (.fork (leaf 139653010145376) (.fork (leaf 138554572243056) (leaf 139654083887216))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2236427)) (.fork (leaf 2301963) (.fork (leaf 2465803) (leaf 2482187)))) (.fork (.fork (leaf 2531339) (leaf 2727947)) (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3121163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (leaf 3514507))) (.fork (.fork (leaf 3596427) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3940491) (leaf 4071563))))) (.fork (.fork (.fork (leaf 4137099) (leaf 4169867)) (.fork (leaf 18858770448) (.fork (leaf 23690608656) (leaf 33354285072)))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2744483) (.fork (leaf 2891811) (leaf 3121187)))) (.fork (.fork (leaf 3514531) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 20738064430)))) (.fork (.fork (leaf 23690854446) (leaf 32280789038)) (.fork (leaf 33891401774) (.fork (leaf 19932807220) (leaf 30133354548)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 17516986432)) (.fork (leaf 22348824640) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 27449098304)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776))))) (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2302019)))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2728003) (leaf 2891843)))))) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3580099)) (.fork (leaf 3596483) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776707) (leaf 3940547)) (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169923))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 23691165780)) (.fork (leaf 27449262164) (.fork (leaf 29462528084) (leaf 30133616724)))) (.fork (.fork (leaf 33891713108) (leaf 33891729494)) (.fork (leaf 34160164950) (.fork (leaf 33891811424) (leaf 20738605168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23020306544) (leaf 27449491568)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 32281329776)))) (.fork (.fork (leaf 33891942512) (leaf 30133944444)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 18322800766))))) (.fork (.fork (.fork (leaf 19128107134) (leaf 19933413502)) (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (leaf 22080897150)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 25570558078) (.fork (leaf 26241646718) (leaf 26912735358)))) (.fork (.fork (leaf 27449606270) (leaf 28791783550)) (.fork (leaf 28926001278) (.fork (leaf 29328654462) (leaf 29462872190))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,26611551472501694385986224773140484,4714380351965818014967838674951,204715715923834479875035254791665913866,26611551468874179003327384360587275,180786690887054981592196098807461842956,2795589178279578608743152335584827031729545696354209435664,43567507215594198805125342282715154,38944762041267400733681391961640981,42512821916204311943080085215842326,180786690887057399296261342489443831832,180786690887057399296261375476134842394,32886730854116157514563312765433374896712696565791,4496476306026850073976747790371,40161567950068951842328705229721639,334986226631124635566015799560618381352,22068687851214777970012097658523692,180781498580256658232740009300354928687,43567269502090665129625028923592753,4753999269073820604872522731572,180786691055414826934773596026428461109,3169205089899514502266808700982,334986226631124635566015735788138663992,147387617345,146314006597,139865002054,136650199112,310722272073888647323062347,310730685878882878553591885,133428187215,3347527697054309484932488564816,146311647315,334985983202574757716887362800646361172,42918648374063510722972253082226776,3288099320137791868688260272218,3288099321908733349556975439963,3268289863133344097525284802652,26854801702185222375792807223038046,37930991825220477128802,310731423911032702999990371,2341300881777161219535163002824500014649444,329668097554835392535778668967513034855,233962301564951795799709967101868380265,2206991148294064896001969964121238533673771585601999573098,3169281252668872079474821173355,25962752021863400093065534578921584,1644360053834124851057981014944967000494196,26936109646286007343011323707789430,43162096766047774152942870219264119,271180036964453118732863071963556089976,24989711368122979023220606944546938,24990355211791360284353322327609468,43242750948432238402841872903016574,180786690857339584946068513693184036991,271180037251692689122488069898568994948,41216362200273177273388948142854279,37889938074459964754846613085687951,289791500574972739693747890257252716688,25962722349988821341376621411569818,51026217428439573146002515154119573955907957744179712616239260,265862232723678548598829143839681810590,32454242362093741088905258800255137,2911758290802637286683556647074,271180767438245461506337321580575330468,289791500535351403257753963260164870310,760349891013496714025773096096321950924712764856275112,271179956122054270383555546618413191337,40242836246231324739646833957540010,148459851947,4437082994599965164110731022510,36348465030176330186136438178844848,760341120219373510069379499691123885335545539798700210,289791500822561956476607493682885169336,38944762046103104066176506045403322,149533593787,337644439194159096572332202881644892348,311059148824479106845913790120268009661,22068687848796335998934887491473599,41657524977320113908159717963498964063937754140867,3961659608259324773984574607558,42594189297145527381072347183255752,35374632025900666463176820036079818,329669314529129430118844100839923421391,2177964678688214697677821434996383518560464,370210605675735188022168430346980233425,329669314529127012267078770800868200658,44542568424457712653901311507501268,334986226591504507170974256626002563291,3424329589804749168920475707445030308054542324329608958339328795054304,2733473160643470340087429075169,204715715923870748239973569215937515747,4555904682500627811459051950308,2693952182760441666778899550440,180789044280418483373714350468254404844,3268289863133308068728265838829,329668097554835392831448998308226797807,291121134486348403863161126539186868464,149534249201,364893693692595524530553202105858855155,1376997623410690678515672364753467167166164705389056248,2373977959347879584934389398718513078210811,26611551472501694331934218119287036,4476666848432088471460024291582,24502874109260193320881697697501440,233962301564917944991317048545599983874,265862475864968302991017218532130722052,281152329958145824537613357308197146887,1644360053834124834132871930343378427253000,3486193907448872446047302979849,110356576607101797108096338200095887757124739272976,24015571422417713554258430401974547,26936099741556029352577140663914775,92815524264693592649948533304910950019669862322459,180786690877146625427060612515202601244,760336735714396183146175939685324353617021030931829024,180786690887057403723516010550748516641,362235237938739197499084771006273753381,32453915510862602248077773164024103,42837340469862738669863241236418860,5268800961895575607762986799407,5189572799381311270169442849072,43486615319706200879726026239840562,364229079932416571308440481596694270263,366887535923986403054248095717254959416,44461359499843887198057040104984891,45110475893359959425771834543509821,45434994447018386152554990564086078,138790015295,41944676733798531495709248820711744,42269195287456958222492404841288002,145239019843,145238626628,145238888773,145239281990,145239806279,359576781709455861038937973864737476936,359576781947169365753277156885713064265,146312368458,146312958283,362235237701025692784745587985298166092,44218049870799285927118155486925133,140939399502,42593713841115384949275560861864271,142011306320,142014189905,42918232394773811676058716882440530,5239090400952726481165407818067,42918707850803954107855503203832148,143085048149,143084982615,43242988661935772078342186262139224,144158789977,144159576411,144160297308,147384471901,147386503518,147386044767,147385913696,147384340834,147386372451,148457951588,148461097317,148459786598,148457886055,367552149684165356276360816226419544424,44867086978116139380684467528077673,149531955562,149531693419,149534314860,149533397357,370210605913448692736507613367955820910,150606156143,150607008112,150605697393,150606614898,150605435251,150605959540,150605173109,150605369718,150605566327,372869061667305019767976044467540922744,372869061905018524482315227488516510073,42269848960903835281478738002481530,43243404621879115461828206064210299,43567923175537542188611362084786556,127616597381139409817474135336864092541,42837994143311386508185462827782526,168824612936231784131209582632728138111,41863963074673623860926996015354240,43162037289307330768059620097659265,42513000181990477314493308056506754,8762595218031459531729805416698243,8762595218031459531729811590746500,8762664557181212124314915003830661,42269611266746657269405941041074566,168822178868777292876783065939612930439,43487764142570948211683791339721096,44542112777886345611356556604084617,44136484395272087592125245222490506,168828020777256139983637985154167935371,19148456740462739700920832449974668,19148456740462739700920826275926413,168831103921424778598484417481879261582,45435014256477161523720047385776527,25963197756440607443559670334099856,32778889669979767178158737272541585,26936753373896771997326899487871378,37159692081219635016118158491750803,2537314159353602726922352380637617653879188,2537314159353602726922057232732438301053333,30830976061325863755319075576123798,2931520601028285667213412929943,4555910727129671834804542804376,26936753373896771997326893313593753,32291636424574613711617968346075546,3169281252668908119266956415387,3169281252668872081673844429212,2852329912262680086762054226333,2852329916837526664636671988126,4437086614293784211702045217183,4437086614293820249297304687008,3486193907448908483642562449825,3763492480381300689683561189794,3466384448821147227396076671395,3486156430305742534773857849764,3486193907448908483642564022693,3486193907448908474844321943974,3486193907448908483640414966183,2674044787859293618926168248744,216680227991626147812073671582868935081,4753961791930654664802058637738,4753999269073784576075503767979,4516285765982939033117443494316,4516285765982939033116906623405,3941811461496542637806823084462,3307908780684068547398021353903,3307889435804919377075756274096,3307908778618033211142551572913,3307908780684086572792720855474,3466384448673483194015612342707,2733473164185317259833700913588,4991683760158784831759117455797,4991683760158820860556136419766,2931567749578026538715247284663,2931509719957967308410813944248,3248480404358026903089242706361,3248480404358026903088705835450,2753243933792595895187973280187,3684254645279851767947855532476,4714380351965818014969986159037,5031297842006212819711761977790,3882421773157893877671758270911,4991675297235325671585865273792,4991683760158820886948710453697,4991683760158820886944415486402,4991683760158820886948711502275,4516285765982812925730270482884,4516285765982939033117445460421,4575714142308998702820923478470,4516266421989107470946063880647,215350837716757361801984392577199215048,3565412400770423373424914338249,3288099321908733349558586053066,3288099321908679299764377227723,4555885338949590164649665761740,4555904681762703998716461060557,4555904683533645479585176228302,3684259481425906158219733635535,4753999269073820613670764810704,4753999269073820613670763237841,4575714142308998702820921643474,4575714142308998702819847901651,4753999269073820613668615754196,3803107770711970567280909095381,4892646137688395506226247963094,4120135278462438794664872514007,280485769175762097949789580204547707352,4714380351523042100809141457369,4734189810298395324043813130714,3406956072347351475513652416987,3090043418600422826864724939228,4437086614293820240499064181213,4437086614293820249297305211358,4437086614293820249295157203423,3803107770711970567280908046816,3169281252668908119269104423393,3307908780684086572791647113698,3307908780684086572792722690531,3149471793893482829642153791972,2674006099871630507778622296549,4555904683533591429792578015718,4555904683533645479586786841063,4555904683533645479586788676072,2931567749577900431328611144169,2931567749578026538715785073130,2931567749578026538715784155627,2931567748397308810611199840748,3248480404358026903089244672493,3248461060364195340917863092718,3248480403177309174984658391535,3248480404357900795702069694960,4496476307207549781085215986161,4476666848432160529054062219762,41216362206317068411627154429088243,3486193907448908468247252177396,36348613611995264012428742509990389,220665883688486002845391156710414389750,36348613544294680262278551577203191,305740695368295163999969028906449015288,4555904684271605314527447880185,220668399459958907385740074008964403706,41216391921713714539212265485668859,2931530272877618485211369181692,26936277996459205673996728802873853,220665883688486002845391156707193164286,26936278003712760627722096963097087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 24993620897510937851116489765049646641488372465604833785508329723232080545315712997051474580526115319967455264572091840617809119238549119914538401987178713361138944500858948018639754613421964987768171674114013206670784402800673277935954128570169925282120225784229757977748900662198276643772286358041813794702521932868826677760361492504977985532590307549140938713349005588717589340890675805534350407204602757784135563154942243544817990823959154138806239664916592434699231682156895613527617634510792416599845835154141321711172414950651464749284204335307076910442748632216296168763113692665388562677804222520601120373402116058794367966916486751485542318843739689083843548254020865366914447126792661749282520800820971931675593209122892881736031581899056902764292281042175017834982125444161097905097059351313630791466084714399837445254137784245084556793254301925656173590963269178782025378901509356590541246064812069024198770659568111092805469597381949387287666038573975271444443442140862593505794802261515930874526958709794312641179834161341338634230428750339553527869037805773942117519287407723319069357523311937488265002170328206173253576607694394822101670656446625905519697033100427429716056033968274656546856733525054035177120227887306401437026007327290917122015825788387319575953018083132281565763786871575877445622159479378460351216524638096901000035260154032258084770318543595091410271346090671114770040622803534605553140335407084278353860339873129199553569744350849654064511263869331269042085542312200663849035770250840872837337204160643185615716763023678895608803311776268411601112537577911301145327601087088574255587933563976290756507744539697751782159800425755028973049072223648202698504079403957017487348986125821112912395515410779943439171007225675886153569191324986452792878905521551768001114550885721994149850732222553342787582205894196368372116866205901258166271511212512763993638082985836560261855987862728801939525387572611464815134149613324011711686560623449217260043199477562489429055993142937245514976751780722575501132580034242791081119907900513054119301003859992336884362510181728410448486484994344253340341382574462605115651228071865030199568848322987311117525947384455565570079883356956077891674644571606330010882255293929384452399541349645694164908660872305378448402610539809842464495460571878551128467613666944284033821383138137281324211254560715396353820809653877388623736207888323735764165915698950435910930081238678785556821030581936625433649583632066710663178588077402374414086572741010674362861825864050387186195423448627484487857651424719038358805133140320321848895191906692974512321890658141735369868998870781674263408630538566770055668492835495900056668169825131080149199334157334977800391727694116117498153198055154496775793234232315792752005119301676235466619494530791845446655972125676930924658481532219498390183552615645404511106848184089208882039821767192958905551563347842854170193511538221277021275381439181763625493212277481710503045584676033584654095833452815158926078503400609929093949282163550501354081332566690916519321479869066045904361120829258118047627580702174910385447078978069182138918306722635710019517113289367815382148475907347905924711616000279900954958530151734558059406904598046865233089285781025208369967920640969218611271404504116642191848140951437391976815109751197776794558310930884698662514130502575603841383422619402357281242002790354904828607281078302515667244025147090116334761896052143037225327303687613357802801476443077762571413519798755785326781037391514113322620635705173549167232349462393525239996363565625417986427104109834989181200615936590647584948790088085166874428284692491413758224230027554160959228417540294847535077965660266964057843617173193759681688403381584782855385818903616454108680012165096650889340025268622423728520276921264120064974696882147166258414108856530235108052408373239758666224998337457718333400821226921515922540194500280805428716171811944823783523843499764699367120673176326470448079098638358218090980311271759971225780322613488382329370834043318880797275650450667821918476033540825607364509036590433675857431953079431295876539383682031189392689716789132575256163748420514099746793065006279003299859731292180765415403461269995191661285516661860365350385098500547358049167770057877793469225541945991452394822103803687563289627940098604658692104683823314832589238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40891843652658051479112226904379904,40891873368057206489992163032306177,40891873368057206489992155247579650,28558900523671823896985485186175491,28559851265248772581947881634042372,92815524346369336322367099836121172859620509553157,40891873363220765035519318435795462,760336735714396183146176058533612754111600567121285639,4549711394572603867728902718383357571207631371,354244615838900883189965544579389297167,38944771949623418457329287430148625,3288206918668078472369946366487,26936753373896771997313699174060569,7239232804119049745371730425634590856876680098575943128531986326589987,51026438107797457833998108786881445888919152082764960601412134,37321812696675042628810070742700584,372203474579307724337596985681841820202,3479275619725248328983523385117586881175982636,38944762012251852933385782236811823,163707363415856724000925370810305104239307542401587,38944762046103104066194100110496308,2874788520043643710325391624171279861748277,25962752094399687247816819930993208,3961659608259324773984574411321,2983764625646537728249396515536126483567163,36348613544293942338457013966606909,3054543353746787132507406677828165590520383,1341079759528382104999911124498852189135359725388960325,3763604910925408855148904452678,30830530399283615249887734573470279,92815524264696251105940103136656757633790423011913,38944762046106646003185838929744458,26611551471292768566371595600466508,28558900489821163060016115469488718,26936109651121710621469840138179152,26611383109028836191610010159288915,3486193907448872443848279724629,4728248030571272513877362856824835262816522839,26611551471292768548348385963545179,8141586134879372922817173994998779313848241154857617166944,204715715923870747649659740058528387681,4516285765982921018718397141603,3288099320875715681430851162724,43486476661956663344217073532375653,24989711445502495691966087917867622,28558900489821163132080306577183335,41216391921715633288841700593537641,37322139533397595678552304642298475,37159860451945310204367207345001069,28558900523671823842948886727496303,3005542694857550762757587873009091034944113,92815613478567410360157761855444102863691320332915,38944732330706457938591391767597684,36997581374121130480728698708562549,372204042546194121397460360335843201655,28558900489821163078034907997377148,24014927625896553688260121381278333,4728248039213607473803321072649480717419745920,265862476172013705378482625205320028801,37322139518890485843187749662102147,751327671079381300143742187551609514912241527158018692,1481023850745019875295676635358312045744773,4753999269073712500858944393863,180786690887019922300633359198328099465,5031294214637899650934769095307,3666789717468756055520180534594975302442822852179804280407148453794448,5268825141150053860269454463633,28558593474646643631701001491190418,4991683760158820886940388954772,37321971167507623768772758745551509,341258444614200906683808091031364788934652587824747159,2931567749430452586125570871961,2373973971095984761285114265297955621311130,168821191800840131848027118312841203506587338117789,285803329839493228493781202322612228767,36348613616830967308897256181633698,36348613616830967416983647238525604,41216391921713714629284258033078951,25962752021863252519134941309997737,36348613544294532688325962169225899,2700651025271695116664775025046064295482031,1742442458414731581779862038066639269794486,28558593474646053191757860644590263,108163253709872121097190618865302575331717933470392,107672989922924603427946649144337168615704443799778809363174076,337644682622688423272516633379289797309,180786690877146625427060645501893612222,180786690877146625427060665297129738943,218001099495982104173155836724024447680,8632008733586200182221908076269739626214034242293094159045,27098388734991847698855393933857479,40242836246231619401088478442164939,2931567750906282192812317610700,265862475864986437616253205729169937102,3248480404210543035688134415055,24015403015424558925480083706876625,180786690857339584945564070951157764818,36348613611995263976402144514282196,22068687851214777970012093631697621,40891873363221060363568482614940374,200727545010072261828227523482348884696,3248480403915305045320213467866,40891873363216485354801648857944795,1742442458415276285070030045950112242635488,329669314529122175530854708355058373346,13732668690003615913695771640403435356178099572458784887525,40891873363220765053538114991788775,23366871025125746707152700604682985,30830530399283615249898732911465194,341258444614200919313745958197302217302307576102359788,329669314529127008725411999445253886701,40891873363221060687834253123818222,40891873363220617479517355325952751,3049094187148236516265884678856758157972208,40891843652659379770786331343196913,329669071219445975590504187168913101555,40891804034950016725963358953181940,329669314647975300667699457731209990901,329669071219445975590522201567422583542,26611393006504373730557868005102327,40891804032532165086738498650346232,862311080207371770828475226045567417779263266879826537581291836155,11330096293040006539402480719477573655202960124,3248480404358008888690196353790,88431287059663199562113333663126607758584455467775,6228714461587345058408055189233875411979739081919084565250,265862476172014912385984982352971141892,156864157617870762744337563727712850693,19148842992262549350840910433325831,271182714529760371142984030935738749711,26611551472501694385977413647635217,1030085803425866628615685378836,11683460271360928952060639893885719,92816594765811295166535952710590408283449515250456,28558870779259482215012583921947418,52093929536524157817630,138253991962742876746046859520825103136,2989209138729742555089802547448706309755682,760346967697946270602603762683033794519740114804871971,2337505251030925999026462626600,225985959905795665316196373805097718570,28558593474646053191757860645671724,40891873363221060147329729265701678,271182714559505990934475874395163988784,354245183993966258135752028319805182770,40891873363220765035455546491966259,26449272401930184010181749831209780,7405832655303098032851550218666524904986062293192180732726,289791500574969112473386983034631885624,289791500535351403996074101564446774074,79197344571,128983942544662694295178733459481759675131256476480,180791640716103037802978328794078909250,26611551483382321910427464744833859,40323946020773539127899096191275846,28558900489820425064139181500928839,34238985495088146722386423364817736,615378959296248039395660619,329669314608361218967827416766899295053,180786690877151461277913056608269046607,269408099157023010857464874322448136472502234062623569,337644682622696886934710375181049500498,3307889435804919377075757355860,36997502145959058812132676432302933,40891873363220765341772897511543638,3054543353746787132508587269448883001824088,36348583901434321181318742463746906,200727545634048443732645679314963469149,181245383063859461870383145730450198027520330601313,36348613544293647100473241506714466,36997502145959059028320866741261155,24015403000916416018380011912565604,26611551471292030570492455897830246,3169205089899388377286107468648,180786690857339584946068513695331816297,2700646372324623240917706738804126041772910,24016086405474498940258565040116592,372203474579310141894088338353777873778,2700651024622628291533423876722973665039219,24015403015424706445376282910921588,92814810542832622876906183526533030314785837618038,4437078158896686718790319641467,271180037271499730046202059479529034623,2700651024622568841397317967286723029668736,24014927634359181999515119844037506,36348613616830967308897254302585731,37322139546697403061859105378800517,25962752021862366931282223063634824,26936109645077081469344695127151497,1377018814961397298710094143140114729438555031939945356,13046170502201543743410023302569245081415803335084165370769,329668746621658105445370254809787536275,24014927625896258540359344638301077,24015095995414188626730668753359767,4152127990820226573958276153550868164364326363594021326639509989856153,24015016763624011405781651561878427,289792230989307687936742755783931466652,37321961263987309521768161523143582,92814007607106478377819978975958875681508904866721,309730732342969082876227689542533976994,3288119872614595078127415235495,24989711416483701102559725712348073,4991680133381109777697224823724,36348613611995264102518327780742061,24015403004542750683297541253534639,41216391921714895004714603023602608,354245183993957794326849152608494523314,180789044280397931634582743388680098740,289791906767859638938543304787067802552,24014897915335315691232747059418042,329669314529122172874523561740882940859,40891873368057206742160748763059133,57868744179562830861597193530148325863003932300853175597429772981887112127,35537247862103076625400500556862401,36348583891762914624417102766183365,4555904683533627465186666746823,3049095516376232303599166139747339716334537,4437082995780556760633517315019,348267877318712142683245419468543038413,2983764622806425916699480968589982935487439,1377018815095212671564847581162046186099149934054970320,37322020685109933053746711951348692,3307908780684068547398826660822,351586159847331051444157930458828608472,51026487198542791141874726225649425525028707017680995911308249,36997502145959058920225662143009755,180781498580257865239828013289903985628,41468604950067456087008,25962128092829455029901055595910114,28558900489821015504066916299674596,28558593473437275036170014327575526,40242836246227044608562604036068327,162184233775764140360870569237741704169,40891873363220765539929073771058155,196739779833645886687998519554443842541,2931567749135250637747737105390,329669314608361220001169399044191556593,4991675296496897394107794232308,22068687851210498055109441380160501,40891804034951787901631408023180278,40891873363218994166102640828257271,2700651025271695116663889076865795320353784,40891873363218994166107038874833913,38944762012252443193167342312887290,261213910021372086444056251403991979003,40891873363220765341790489160717308,36348465030176330186136438178616317,28558900523671823842933482558362622,2931588303825807262225699214335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 106415610238940029876456510389268089455498239919874698032096311587412480097655264506612816691106971914869209434428278431325196433835662136781966762852299686717394842221029516434769213847196596563147563050458730561372510083792722781931954660290419702664744784265055477495031462464325623003626218885299080925113425267691124988014907710011784442195469288873821172162748100702706263314177865875932749043649863945502820383403883546550776648095011353408816039677613640449357771030602532153322796236676366290006084541414847876616641380169597162423465396371612915698688124319354058527685084744913900700586009438824596870094486590911575269422243023378478694183153498076771534866687915404809249928572795085037022623803225127888772755357489785608380359507021510506784587124650005601977291569370222934334939869147969331244222099446090468709931867652269636065402227559744252405134241951607869742850021748752569262864028399318435311729657863786920570083928486154827297817931388176307201986693449542832444258747307904281440111215474927927679185341400842066912913376717566666880509114498978933058264843534210971475089443010672448373602002176900286958463604287733650148922527899368245432751350251297924585492155116341946019602153494615932285862171869587790293591435300148968317233255829734395050760696394728981211447075113941617399341738286628825268361654423627071560580840423089297483683349171399711808665678216310043823053778752004140056560717682261581160240739793940208175799754174593466584865463492815109960277628005054045545994300654074363883144173060644377954759919699610068196896068471532477810515570963633793304588742923256565283089340313037271565581505196066239743061687733717246254416624762452862060798562188175728906508092203644942690256165903687739187675418427217276983852288642713454658545862370595549489721782874619682643841868598338653482546822079734697572175063856559839910459351073441511912457948722873711617689520164338685635271696658217286409032574228785756657126300539236211813754940224461132733222429272678842652648962879471734629409716255939359332325465776321947020135872597098999818267547696484352470331704627437277904749568594375212047009227915407897310381722489075906631453088033519136148877400331936974895283860599790842203573855219675889054311832041011236586071899376289354573391297142617678939967402621087101382872891291282968612595509523348047954268624855108992337330417287704332892308976504902886825521282944749435424332491775054970540014846686198929681269131486246204805839611866019255250259780074496435544131032424211513936959733951904697820244456692163615339059552952226446416502302002386519074373791712223350064750072957393795498913607290899796151878271592579901195275813072062975997780023762770220410189747394109261302129996192049588203587509064260326474136389007432933256968816620254744324340648935499086496420447110085087081494280672670389629251065407061373410361600583394196649888993070669521012674364114143575549796683710387847129814841389015661018007867210377897590665838640631068057771062347532629560116137470080985087573357135933849468069217199575447330126514477740627699327757260530104968011800197625276923461918984732252694893609351015632164188693767082903403084765590631781141486600405295946870685759385903546630530671137429847614050546803024120949228373482921703015270011143888061549476064153970351133054044169435287658343131456775079885997501894883740959806477484833682542656376588641426940517949759069105014301976342663904336241171168979769852447694192865287309206480494572152752676367452476081493475872389628104800422040614679060272399193829788424164090165413586566697220731377402603395064086513759057297753897045448376120435707275338787103243909189989783426598433658462865556079457170350146339537536801429412159416978468202975610976124775613898089967329951946197083594534587464549390146485203201224790952188124441936618657689849267423936787107461629435755705163599554893518270589950677873453559223870268260690)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015403025095965428340726094664705,40242836246231619959596413208761347,2700651024622568841394661654154507363718148,36348613544294975410161736666747914,3486190280671449630956797826060,92814542933886252825460944645216400648388741108749,180786690877146625427060645504041391118,36348613616830967290882855793103887,329669314529122176121204561909292471314,40891873363218994328232227413595155,4991683760158820860555331114006,24015403025095670316473141196264472,760345506196178250000300498251129994219714480401486873,38944762031595994230822947792098330,24014927624687332720740317417149468,38944762012252295673268945161786397,40891873368057206489992154441356318,227315350190566762419493051415436923938,289792230989302851790598324310127547427,27748455833809861944499745350947880,24015403025097441311990608369849389,329669314529127012267511116365095769135,2896650335486922270927977336381814061732912,271180036964461581656322212317681587249,271180767418438420582623331999615292466,3050580465614582504431130121268,40891873363221060651772470755103798,829421885018197189747188922314487992687526069657001245247674258491,1644360053833817841928238240636792016901180,271180036964489387983389212711083316287,329669071140206931710737561194981758019,40891873368057206652088755677860932,40242806545342525758679089252144199,30830530399281401352353118770598985,3169277630613869768457377846348,40242766921589419978316412020593742,271182714549567412066698020513477563472,181244044981035924937849545678570439377933604230229,34888101777375073651259213396513878,6794577987854740831413374264273098843541893816443281488652557768987737,34887487749443295939819111531877466,265862475835275876673440246468148991069,33103002145452433817909320525550687,271180036974392908297564157524103140448,271180036954558061341822885191557485667,33103021987555305858152680596968549,26611551471292030678585444024489062,3486156430010504537808870347881,2874769911014061033535527164686005877150826,2931723702337012479975854707819,5620277838513471104152997434859958932336874609,4753995645838190659735691203698,40891804032532165068693313815286899,3383679019506195164679838232448158383390542095068301686511282872751222,4753999269073820598275452966008,3486193907448872446047034545274,25962128094038380849515685307487355,133425566846,7441366580326738010618409996212678842314710089478284981836557233820804,180786691055414826935007816193742738565,218001829662727834746766376423557010566,36348465030176330186129841108849803,36348544277686380020871756803511436,136649413773,36348613616830967290882857672152208,271182714648602611815201425556213863570,200732819238884918937041060379077350561,271182714549567408672370972777689912484,303082807254484881893733984622384092325,4536115777825355249546074100902,27422946905149826026989546490664104,309730732342969082876263718339552941225,19148456740462739592814643741037738,1426203646406363384273394832555,21905774902143333542426947486848172,32291319492581300620417374741435565,23853123972658047252902510973785262,21905457970150020451226353882207407,203386325559850936588295129537867519152,36835133924361464179372770690438321,36835133924360283479665662222242994,36672854840491326993900825301062836,26936753379942138965160792841163958,26936753379942138965160789619938490,3169281252668745956693143196863,4437082994599965161911707768000,36672854840491326993900826643240130,5159836853209985630387390551235,3486193907448854431648526537925,5308429557937433653837638603974,5387754442782237254898101228743,5546266388730122256313482351816,5229169955971864506967905408202,5318272621038750063339484910796,5278658539781617894542712935629,24015403015424558907461287150884046,22068687852418981315028874801878223,3486156430010504537808869266640,3486190280671323510374143104209,3248480405686318590380841637074,92815791955315706860669404624393701683093110199507,3486193907448782354261667222740,24502874146737336648951355551454422,2931508511032147689380639904983,40242766921589124632237455900677336,24015403025097441167866622859056345,15577564092362419610404890259657946,20608889255036149900346433734644955,20608176112099727232273299628496092,92815613549351460159653088423135823519259230672093,35374988619123491063346348387079392,180786690877146625427060645501893743841,41657524977319446616675792362226858838780171883747,760341120799236457325202049467025807126419798990197988,163706025333054456176746963439358066351512062792937,41657524977319448158416254658033963592196535981291,32887310717063413337113088666322112093838343509228,116932263533857536659232071598319016421005533418733,1484762177746926299468461386946955825161184173786305774,112692759038186976157081186305158818958779754252025966721766639,13731926382360396385415947527518626607452636124319827105011,447606166683197760683615782468577704922341420401486074406953391351,26773830569670458164952863059580153,8762595218031459423623622881809658,8762981469831269181649889574098171,43162017529416284924488251405866236,42918628614172464879400884390434045,44461359499843887198057044671304958,92815479565184591517281081218564996440693279757567,4728297049178066305686955455784187424462181632,15745110173908939150254142969809128699843417345,4728297049179121278206568344148675895746467074,6228813244119153518729555886327604694131897564620474225923,993845969037969559076463646693601009167681156938831108,110355506171332270396523925940045996997198638978311,105262583033126436868710354741890553928132723007791325388051720,1604372926958157698836743419768482128931013011853153545,107872386159347065404812297706829627713147262336835170689193226,13046170502201543743410023302569245081415803335084165141771,862311481966456641026256861575338835238032302225819112693119128844,26611363294734209913816903898600719,28558593473437274946095822220039441,43242939167307185580800907216590101,38944762041267400859782167568880919,2221506863867792269269239825649769678378267,135573312799,24989711405600417246976269611570469,27586176845448406481615040281187622,448747355682316055736098403017985279948270307835584764112741900485056958862637,271180036964489387983281088936362644784,307104498373771494882153778,297767842154864438412470994213272982836,2901971893439123215611988925883110001841461,43242770778445114142980012639425846,36348465030176330114072247071151415,197679426283923579213880692485105255692596450104632,307102727558389216710104377,271180036964461581656322210144965104956,1807694918770379624425913676453740622091581,2221506864029813853147691788967612498318654,180786690887057399443330880924664698175,2765985240126282349265616979947581249819971,289786876145961771415217476801295684932,307098595055344753263908165,221990000635886997492072603123213342027,307092691088311704374089036,40891873368057206489985558176896333,291121134763639718960558638954847081807,70713415545556420663397314552393241745623723355180660703008082,2613538739745662274538548713157635013481811,307098004867629581708170580,307100366086913007689274709,307102727270154442511881558,307100366303112178082125143,307099775971259828217976152,307100366302975838640280921,307104498373648349579842906,307104498445846681106126171,307100366303098983942591836,307100366303090187849569629,307100366086776668247430494,307102727774482833986688351,307104498661913910103643488,307102727270018103070037345,307102727270141248372348258,307100366086899813549741411,307098004759420045348967780,307099480607159876518810983,307101841790401311341417832,4714380351523042100796253967721,4714380351965818014954951185770,307092691016236518150116715,307092691304484486487872876,307102137334557287205180782,307102137442643678262072687,36672854840491326939714692990801264,307096824095715345620669809,307100956238586188086515058,2700649695394632506612532377560599725741427,17841979199965359313391570858866112563914478965,2177975979803427210865569337747048438961526,2613538739745701888620248441083411248321911,1807748759076165208798209970723389540046205,319035328422428814844518722590063596928,2482868981214209553226515908608379830277506,337644520363417635294140503757097932163,3005542694857550739783865175578043629311364,8632008733588430256761035918127953055049999841281783895429,2700651025677343308732789910227289700177286,22123733202348796325780761777142902551640151431,168831104307700759727837183830066075016,2482868980565172449537177783648903695308169,12132988410529487845262913324741374078703900042,92815524346369336078631532366491218702825454736780,22123733202348796325759001112389839226495440272,181237622393641339987643193084895137226668874569105,2700651025677343271256385154482122902607250,2613538739745701888620247702460087010727317,2482868981214209567732592672272606663415191,36673023200336669751432079271695768,20339662694107534856487910726304251674800559513,51428246199602446869083116907891788890934488560978034407511450,17841979226549919229089887136296611860237915547,2989209139297838215057717644996720462271900,319035328382805062181045809542007756189,303084592264995999675852910796560799134,2613538739745701907964389990706762773566879,329668746621658110020739245842059761056,38944732330706458010655569989899681,337644682622688423272246417401647568290,3054543355694136167962090991794786087671204,1481004571746467187767210688394810408146341,2989209140271225485962591061879407082083750,22123722304672342468755000945334332343126988199,99393441429340613948591674829854779637900794664361,3288119873500074831258585699755,350923493198474048044319940170211464621,26936278024267008336379222115620270,13462201165874805119458173988412908959428935806035683579311,23853123972658047252902511779091888,271180036964486969098570148354213025201,271179956122054274811332581657615799730,328339924254255804863683548356645459379,22123733202348796325721523968755524794784814517,38944762046103104012139896580642230,2482868979834837333078270708015549223671224,329669071140206931710863664183571387833,1595404420867097256681728889255074673556724579534214589,25962752021863252519119547878774207,297766625527204496146905902017716164032,26611551483382469574447648922146241,40891873363218994112033057020745154,40891873363221060651772470486668739,1530005232583052626827539876662878144665030,22123733202348796325760210038209453855670146503,2482868979834847236598584684810774732215754,2700649696043699287016580255654956723738061,2482868979834847236598584684806376685704654,12359349148265372008060918864127908967869342491816001705426,33103358707245695955364507380618707,329668746621656897552262067939249231317,4991683760158784831759117424087,329668746621656901094343174866144335320,337644520363417637064811762051101103578,2945652996169827547368880404364900391917019,579284300149198198074461478048365129535534717157441776495084180959,6228819238102832830536411898198665575206750208203872376288,366309541181893057318065635,1383073047606749506757201025117869106009574,168829806045311986642802978378218903015,20609265639590651898085404767032808,20609265654098647177176492921984489,20609265654098647285262883978876394,168830211802448826729405326532506195435,20609265660144014235084579724989932,20609315163236851997049376003724781,20609265645636166547960479755933166,146161493823938812252222616162156327582207719249391,168832483491746767561028375376466154992,168832483372904524527501631934532294129,168832483432325647298643600667748734450,11230887671163994474973621637045480387132487678542672401907,168831023108737704692656118664849135092,20609265654098499603223903245571573,1370957967805201417163056900149885376535218642663904758,168831509886574236076400662001811330551,168831104238376118413894083522633012728,2172531460635093381225524136585075047667194,2613538739745424582797893724418202455643643,168831104386928924013997778607467271676,40323946049792628973314624213423614,1383064405920777163252889928782824190907903]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3462590646214286024589838745568590514555964139804349479328211761484659972311821123134701671889220098438302078930273544081294818073265263584596180361024724249173499742552291278683546542733558069825835419013975346802986994201068303237059810515130629075337638534558679587294661573615233224216861794168650918124261780683568365441959032125390949521257114127891618286621875263905156200456956143248118349786202640856053459673008521389606350823200717298201692288517357979525308906565770449951490755305687188809177338419228758749909499067532357045361047917269456772599086432451682758426758467391040849031070300469710857779034646124530112103485006244184508356835571374196587192850108912592494485821334289657241210079824957726258582665106620863054111057273983861433212954350731446313459904002431449540748297108584467910396377071317999779418194004396838049096276632051118896881606567327176828572272183379675254796080155479306494490114366602548622778942685604015074119488591484678480487686697200266380835176450358314829482348245797883343265634626602063661539549480695748933750191582132713433067346079676698325577945074466587764498851783756771636555196965558177556172478176108538635035672404935924201147657151159439414644269713212988033747364996955455406693572045745898908092255063370128093733335260787322478024273810411125971434217626656804016948640417835762250001392136767007319712278727247166583059607523337521820726557321400610662773005184037916753587644153968674411785117986334834813658041821962478410479647188337676510172443224700601385320574272294870723560395859093705992118772232608429111133502825402268608314449525689418775371397348390313988263840489952388373530819322844513295638813679842438781045164064551601447859009150178426675823101421825000219202026949796270395652214703627867417418631321194735374537586369753669091974286290093101953585410160786529289759774251261947787490803090805668804862445262748381867036397853950812139802322265033308623757128540768767060280606836976700775685902650820584603620164636768670096326188741863625515841907832752174061184393394163095829939757567002680126365368925723736498899484042716648206446639947269280829404574353123887959953653329362571649523650711190670767234776872593902585237894422119842278000615109054862688784671442428045415701381890056891186805694089304958788475377437906614767098013520416369697511125664277954821312738811586875056966613634340786907583003596225146982751564818495610367650905997693721657136831679327535209030393783273866014353558406788627695746263046016267649445225893476288361912809883809882761155840337923720435680632806290748706475592992167284665264264755138384267643794594175499854205313411714238418132875541687865293834907887168647169135710367680608265381110293431303286050546928276521801957980266736992118302468117499499153540338332585823874601238066491435165374342318772620918820630128277881576502705681592342984545494169444815802181136090416368318098036278940011991057431258382066387123342337949098288183017377391072445088752779679977216028488486883883519925831550421156863152603831092845472775559609860334994247640044332949627119489077905260250019952582549507041357010426155849109476649805279166171919627610743423368854274916275333190862320610778192045968492580032922713992816627565798888080555108122964885337573529421802132219703630859021634794534806872641756056419799918767899317484211907975066755691235646072941750313602919330924820513451790079528949799384645725379703382227247030274293781805866143101127673798955868109253911046612905423312874372875056272334431410551078773312043545840677194496226787122931773201071069948434364115149661065046148817868088131999117920928889630392076565109231332179174568454362091609030525804180170297221222395107731251190588776633753443339958609707217764568532874196855050804885228707227368617239731688425681051367542248999138944342754540020473582585793366490024216853537928599669524293527396169883289330322253658929584135106221813328255489712485131327658118294076491679340174012240005209699764214553022952134147927026963097720839924029384166235216864474592366077544450006408549952233988329923269212676711720275030541867756014005529076916673181004665019249067135864267651190565180496734933282922595577363432438096809551536257241017654820019535504689155627213604862387527228673856670790209066328867521919770094349099791084964454)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40891873363220765215667701577127425,329669314529127012709926804134576002562,168830211743020449517901954486183040516,168829806045311983838897879174367057415,2765985240126282314206768085022545616967178,13756446315397729483386849622775692888435250346410595259919,168831104119526621087579889357268850194,40891873368057206688117553503114772,291120647708510662520489239448689251862,2221506862812799948659614123184756757927447,51026217428439573146002503855925077927526420495823320274834968,3424311485036062981489887864416223600185320218293290513146367787275801,168821191800840131848027118312841203530778204542492,107069505615490646057029528997785546517995098511407721356564006,1383058424394796122671637311369066266924589,11419364616688397347538413493722513543646287407,1393965405687933247717782063706294398096945,170161792686515289028049539732460672563,2297891170954439507351533884982,2765985240126282349266649871514919418336823,20609265654098498594386786967000632,1882544194381566052041068097968746529155351919469771518971182127625008501555074622,92815479565184591517310791779507845567290858739263,44715231907040337172046,2989209139297966947523619344821983505225296,40972983157109482426880936254576213,175397146440005364041781519680962220843193746724441,231612230420841123749709344342705025052066844727223319749797608360104908560078,190364379786527528689797573576860951731489330009814,37484250264677715929505307776456407,319035490691580149710042763475686921945,38944762031595994212790944479876829,1353055303008051119527581020855715185626376378377836289,36672854840491326993900829864466293,2221522815901806024761582831198841428776824,904041075565377921906117698301859367216473538402981753,40891873363218994148061854039775099,297767842709465203822978041957615835004,229802647850514964564453562128082374192971342465447133624300562655087874381693,22123733202348796325780764285900096576139171710,2618983257616228930103159028334620616038273,17201266187924727652883608269264772,421300192867131270303997275433830873013789851953691638092791191429,11330145295695090796410666288185233365271648134,45600675622578395649930,1383057094192898005207434021762363069699980,297767842154855974751142071091638736781,341258444614200906684619427034428554374291904668997520,38944762041267400769710189517477777,2613537410111780598554251632504372954797970,108163253709872121097180715344840718336929064064915,2482868979834847236598584991055549393409942,22068687843956943137421666868926361,1643335103256201796808859129444935175675504619952674719,773480752384426942486052782759300185760585278220413431208395610016,225985959915699186073219292574439839649,225985960004859883121437423467369732002,107677697782156332955455546982673157297491663838976164132886436,3479275619725654016804185228305548730739824549,13732542972363032862693182943045194557254265707078544201638,5486560503535783591158812091441884316251035559,13757044946469004767326903318899759094787140334551602436008,140912771868636766658803033198345426859,555406625929409567760572181243700776638380,1377628529330326676726787055228661432883118,1439800539904011401719032146094935061124998642252126132,372204448214187186445011422085890054070,311059554472671179879322269065293731767,370207522650437814187655836135850776504,319699942380678170810409314351883622331,3424323005777602120505467355105124007894836638812103108868624412841930,50358565657671199265650509028921550273753952658135108335953409629466531791,7486669393425572423453559452543766325725467912344804869874991845004260654620044822751406118976530552518875100,11330145295695090796410666288185233365271648221,6228813251062044603079791875073689515851307363907206256607,1897367392712039060790779665510160625410161554449046871061690853227773149739259902,11330145295695090796410666288185233365271648255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3677047214582952978280922286651838350947882531933106383090987608772766323424659156136418038117188321347008711090742943103349028553688063304726544902052366554355490018881288280952828852025255059825004573977512043885772186910952351272116685688820767187493823021374693143885936263333589877662603606237860621598353327583291494812455287938272637629951112353554521655641914340639384113616119601870363178643202302420341690231090549788816120279278913394368428699909560333411629199221806760311860076749482471632405410561676502999139394390452546201804002927382672787908321221351241035338108123539919235570057498268237055240196921757511865458126247385794298341151621384249975318826870793761409096138724551964681736310057285459739497386171433119773328333757508824908943937264256878835380751590324787099500169457456930051741140766640181304353680051881455976822613238991112351252167399809516968562885974273285933830212000098275644937669690866756111144701536612802926143723700975579393756351065834612184007144055306841616415238636386351019168929299533797850788611997972615637190554484869905448382610628915955877299300237438528773255709364366023442612694109703048726304836897025072758780752328024749541577361584989484878397804143527029742831187753017467116094889367505934579021511309758096690263424501304370845756710550616338393032430611903612960794126541541690273106173012934100938582021685945759474259448335329088599152199757262599641050498261900475255699639803575153839914108194353003491582758406544694107046836646613197603020217707491339103868833302748693301857299300403243360097893066731654394515978301178485213590242598118582379161454866400136307480913607675156740620244213602228926715937865800110408620244658143522388369247566446067782103218908715818760550941598521451165926493600714222741584308255509296867389592120203144593583631051420784209078703939930738624153556973914422887381864121978103581586420757460078520081936853442022386525259250092489312584893754682424838345201465806613990116534331493475293390464060625416582493923089948178959039045687574489386885960083306965112561472587013692670230620024892536136554269778615751750250955327803999518691851756495386843281400024709629986499325724927579895808558581412447465017362702177543649188217536982396521882304492413056161151485380674510998407730187304881583862247297147272448359838630433156599066052634586782394468305113292489068620804232930260513172953328841875339595227116611921124126667591561074529454877843637265124101998017957223170177867670006586534162660152430044977544420872953656282359276532536688059359155700113959739870073896164006434245288894964964379731521215224730908653991954625199460210939509016560214249369180580013115711079537954289422422185580602053797527861115647617071680654313400504777233666717201596271463009528216980349305346810925722953624937004694551889855356060106117479109682927193025028914483039523223373472405059625926637543163447945636690107734665114931130349107623008512325121689695546845220359702761272086107326264669467977366798196082117943270784317945895379921355787657093562918390087799470391960978892433291878858764071984029942121404124029026906427841288481795609135912785966512288406650262080011993088856)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1383066401060845061311529570453636579203081,6147285844874749006145087086583358189386578362839062278561309780809803,1882543291191418642371765271084590952520820315558014578545160291592433820038699236,291120647708510662520543282644217698537,11330014615965239826388342536995014070739835115,24989444021435215460420347501517036,22123733202348796325780761629568949961963739377,904041075565377921905630841241999991822377204750489843,11330090804651607607377783203187579871763503350,33103031854804450847416890883315959,2248360270018290800717692246266,33103031852386599208192030580414716,36348613544294532688310568200706303,37930991895589221308675,1508709612825422694284287068081798901261422598324394246,2099763927886437872923593251083,26123742508572972947725,11330079948851434335236261264991129612573907215,92814542933886252825460944646397154398692737751312,13167719555614527817531649824205329782929833043260092815633,20609265654098646168339376643414290,28558593473437275072209806731254035,760349891013496714025773333841266558677925931868166420,2482868979834758097655117669999100532496668,15577920661409089415911617509562656,229802095616447413006813999754553881933011088494822187345398608151166652717349,337644682632602820524849223268886255910,25111423198109535113332885581654124277511383157483258131880239,168831104119519360743647888509736720689,44461359549411616743750903688960311,8438462922218652144573797151906104,2416733410593332912086616512826,2248356640289046589891889731899,552514816676287322310940988,2297891170954313393351990286653,4437068485128946540528741947710,3169281252668854067275066939711,2700651025677343301479234992539514651941184,186768216868048416360783676347496110401,2700649695394573055267796841250012818446658,1922010519275993548615007686744275989666116,3248457433439234608620227500357,3288099322646693184499247094087,4991683760158262372412042156360,2177975979803427210865569445855443152148809,319035328422419143438232021534308178250,36348465030176330096057848561670475,319035490691580149267321009060750694732,303084592264994790749222646035436149069,25962128094038233131441308874840398,4991675296792387605841491695951,2482868981214298688535087726221432170355025,12132988455730055413624672505803320173254678866,168167545084268393155125295984755382611,10794834846150292915297037800674564365531322708,112692759038186976157081186305158918002445377819750362874648917,760349891013496713359049757315645183597843117794269527,4549891071638355204385110300131858758770989400,12848960464113831284714535611809212740503681601742701697370,8632008733588430256762367499071440642333503468821244451163,110356576607101797107680383093341082296983585298780,1592550110132024382740481360176909799977499658362657117,94419037156302117002691990082841177079642732457018105227057503,107069505615490646057029528997785546528875578533956164713027936,7441366580326738010618409996201788477101776130325249781166719811328353,413046755310814839438456815484394333870361783832884797891529513314,105258708695825956097131514980273238888610954925605628286409059,229802758103218512212044445552825504047262901722280995739334829980099625228644,581530805432814117352053093,2060145019929749903983484868966,5278679097571677947133996210535,92816550196992658357762614923343839204789440158056,234620424716309014562779574406723246441,4415972265571236923769334239126186433024465258,4549891071638355204385111628441567045143861611,8632008733588430256761036486154271454918305930319716424044,271180036964453118732862843232924768621,4421878881678366561323925612962742702193758389076683844097415449942383,11419359161535729140109969975728502133705283953,348930787247542048227791371861170952562,426761587546799704031467892,26936109663212002033449241367943541,220665883638975654828929671084488694134,220665883629064880959728941110247463287,350926333013140101358080030046031255928,13731926382360396385415947527508707368446312877937839839609,27422798341464189054900973045127547,38944732321035051327637748905187708,329669071140206931710287196826682005885,40323936174083364916466161992636798,221990000596272916234886397727982688639,341258444614200913996833975057638725687079334980983168,140913745681813451726148126357649234306,8762912169371864912962428359252356,92810974248347523759699649386025763366454081722758,301753417108369114557421735297004181896,26773830569671196034715811441645961,4753999269073658457680864319882,8032388858218151860399957738625421,1154293620390724185637684026407258857511312,121319088017330268441941222807873188454673724578194,1069699889406013868998261840277,180781498580257865092398186884493482390,22068044119972070678404813124016536,108679190134245379374531073476263069138398550638346330757142938,166987892019761322004197919352432537233006940395935,4753995642296361760984998615456,28558900523671823878977684820203937,26936278010966315509361283783072162,220660366912704817580584099726724831652,32291636445128713828308099138689445,579284700069180678429223256136421934171579485750063190123909421481,28558900489820572728165951742056874,28558900489821163132080308456266155,760338927966884846607615495076739648908233372403177901,271180037271510610378578591142101391790,20609434019986847785215778357647792,159522208010750405368408703335570086321,28051797922444214837916164869145319969879858926655715661174132634028480947,6228786308278691303830858555485959812455237087472497596853,41297501643060979273122206795635127,25962752094399687247816819125557688,92816594765811295166535952711033166170015563454905,24015393153007870083274670648596923,22068687872975442687037827812202942,30831689114788491990253233103575487,4040897443360881755720910543297,17841979215916095262810560152958046983281973699,41657524960963959850114272443703956408225908234692,2482868979834847243853173791241119096773061,177735384003760520365056612203318711447033788479850412985051879882,3288099321908715335158465960396,307102726693618923415804365,41216362206317806371462094016387534,21905626349338176376777806958401999,166625995613806476520009960190630100137470622996948,22123722309989984866265883110900077783710833109,829421885018176231448334187833915222296103708946266840945214101974,4991680133381271876496947714519,546329209269126762632302446688593689638892361587204096438724303323,38734209426876690739063992791138856745017173711324,3032765284211196106300435016936745108183518,3169243775968500065764688533984,180786690857339587454879779502661605859,3307908780684068553995091122660,233951997744305304630768492431111199207,3248459852176353591022632311273,38944762046103104012137697557387757,3169243775968500050368572725744,92814275324939882773857221631954077691847097915889,3023792836591350264611886525398453966930501513007939237402475092581020131933297139,2373975297808347677849115158994580443404789,13462201170259309987888758251162808012837767981965888592375,495787893498652666821268871981992328644898981651877479462565962623554940213756,4753999269073784576075235334653,24015403004543045903271312713062910,204715715834702797636837746145349245439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5070756868231906711243983409313389847264221014636956639531355922859636134537113667106499423081901483013520806469164203723574130368869302566635811741080806832405331542833641586610182188803259927813579833881480548000309568115082376031644481445822315058332788534757546704327620312217020494783207875832745073498052013033158829363679678682015611964595199114956157699207184426724271824399420861866142459201462337959320168398148073730871193979584056194152180108040420709463646790565652055001195746243756606594861314561755803951761110978585923753150859223499856298201453816376028298044667183005944877177123101449384597938187922104027929352474331919693264050790914773555448265602013683772304691511269379108576449183278583125775863254240391290526721042368111519743072568223165343365167283338067157270348187314648130113216059724482895878600369745052845810063849043439694596024805127501086870819502941052176431484785457315239032787726780947208558752262598023058698145441527811907703480557049776805859072918601367451139950678962855459164752622778304344003534277983030428736371538537631561808281563094671804674245628550956558407276229522949235242670943237885905123437167776713880476137201416114295041531151815125870510561499606321105393330345311872427452707510131616253651273901465071914563003383988384477564496786724202019137932116097839320707921599976118901336407049237218928757224539252349969526458809846734011207413604926121569740756282256231309790696555368106368844687090100989685413145033862687865721365127579907866884376518060669959069714113090757766509895816099623140954346353572626839964947168577987694947389254355675269198941268033808624483066261734405419779624071239786904080616235563452373544133893793048181644907129799800802522264691856302697712887343921538432623273013597003992138392232370241260937655108458717157756586462986034218319587293676792621399170079559887713397234055252043798017910836598448592216300496393989099223213878396366147431523541117615911529877237359768832840425786126189039907935676587316801007080131936146626029426642877066106434675272963746571137732156227057101930913539157005635378022838763645406836870875813893331135574321185391730582371516777115520972452776210036924902190897892332655921157637603773092655233287295043171228056453181877603595049024445267712853860670774100087875688404122010051612740017464320926591581890948686016352748139527442913332890217560333867060475611870338870901549939627681178240741535857648727260758861602890537147968984782376021560425794126568659851223575385894770686107374373606178054317434943181101632697438029989288975509155786294132916032764631342387181145757586854210778738372194913724121154072418670843280474597381713673437232604074144014173268028029462576785676993047183643003446369875105533056210227005093344217695589424432960029216280337383200823684065338267273932077038103920679754760890321198748607530635061851494483832006795591346719486482042216024777619195007613599932672268943428862962781530753358601993038610970565121176036610279442024072800936640793760259817457318271225494559576841575512677000575265177464188224899253327848772618303329179353351289626333303764374085373394407959398182520431537551555607897282282364593663495412882475715604225222457099364858408624669699415166161250964211205269502367709589091795754473612735106075027103142075719092246408586404363455011564175934244111002504877027332244203499156057328661108314588985499952569358566893206306084582325031717548393647573317067025487593306165441125025753566464956938913308549272460509912407878409200300587616396)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [204715715834702797046487874998929103360,3763492480381030438511077399043,28558900489820572728165960600427012,25962752060549764190503218990455302,3248480404210452950499029424648,4991683760158820860556136323594,40891804034950016725963358684748299,4549891071639085450359005602841166739734108684,3050580465614672569824460446223,271182714648623167095909736406833699345,28558900523671823878971075670350354,1017796326450663813898155357799849828476367701811501589,27098319412768532356438579984407065,271180767448148981820602349378037619227,3486306337550006514774914898463,33103358709663842742498945082858016,27098388734991847698855394204129825,40891873363218994166107038606334498,1383064404947162006199666794840146907109923,40242836246230291163457577316522541,175401428183101427229613827673078337083423846734384,289786876145964189709578563828674337331,1619389862125257618810992062754330029348412680049138228,3486193907448782367457418844729,3054543353178562740074770472075605806357054,3486156430305616409793156618822,8632008733588430256762367499002101492138207044738110233167,4991675297235109457012913379921,220665883688493256400344882080453663321,34239074626770975269766216101763674,181237533163437956024450114444493437230557035895389,173930024993113671326719123782242882980912279460447,2700651024622568840187506703956555796486754,1667336615099688483058101407283024686173188112419396197,271180767448148981525418415401665829481,37484279975238658778631905355438700,4745496987223966149690735774050243684524228774131854055501530308647538,2700651024622568861949056900735418999675510,271182714648602610782129703237834250873,30830530399281401442425111318010490,26611551472499923282298785941789308,252563705030939839641123597313348868733,271180036964461582246708094695778294398,40891873368057206435948964282636928,2537314159353602730548834691629103726926465,184168653947468969907482902356989914389424039926406,3268310416200443119517873314440,26936278010965872715445920715905678,3486156429272598746064541981328,329668746621658106478640128922217880213,26936109645076196025629157068282519,1359057690321777570435553136992232079455557307076811416,168166895938199380744525814365227358876,36997581385003233888797828038531742,121319355060043456867103957465123348651404796467871,3486190280671323505973948619425,310731423766811961808788138,225985960004830868458990729612585245356,35374374528327423139978554136730285,353595011656118440685056017081438378670,3367464108536527704703445375670,289791906470745565996116862691509181113,3248480405686282557185776163514,20608176126606247060095259744934587,20608176126606247060095260282723005,168825992140099338964572189810940451518,20608176126605066342367155697490623,20608176079457697319223757910579904,904025729798185958063195223920243997257251875310541505,20608176089129546652041755866831554,14273859949587210197369409535323733765383002820,168822178829169257281802673811880155845,20608176126607575315749356815260359,20608176147160494840818770196863688,20608176126606099486142670068521673,168822178829169257429340588807640193738,168822178829158375473578510065982806731,168822178442917456734300994176291150540,168822178522149246911521943193482631885,168822178324069168038586445271788690126,168822178353779728981435571869367573199,20608176067367701181245925137554128,168822178829178930164063079147588328146,168822178353778520055615952842146421459,168822178829178930164207203133099121364,904025729798185958063194807965137242451791734156565205,877104953577432876103123881263573643337497718231805254529204722390,168822178829178928393211685665925536473,168822178819306840592978487195377867482,168822178829158375768798483837442333403,101247101685547746775456828104198687579718306663980137787955933,1383022527611693805350990160007609935764191,25962752094399687247810222055791329,40891804034951788063798386862332643,221990000487332983556174780021484919524,20608176089130874907695852400351974,220660528963983539463371422983892343528,307095643360067401065306857,337644520323760029755662765191688755946,20608582197542584246071572969036525,19447632862235581270642834838750124726285900526,307102727774482833988262639,194748527886597060954438363504550474099199276325617,168822178829178930164207203133099383540,417992910684645704202406109637721065956942523321244246272074947320,212690516020800142246590349681066220282,168832483650209137956524886657809652475,42837360299877385333459056964803324,14273859949587210435063569960557309063373036286,993837928415444603526005577837631785334039746735971075,28558870779259187067094208282106628,310731423910927149884644101,38944732330706458010653372845955847,40891843652659822492663888360479497,2482868981214209553226515908744719272123146,40891883266741374988945834997717771,329668746621658108987397322946716900108,4991683760158784794366862727949,12359349206360820453414006591137123539552439241546044021525,168830859918366739993231456953384606486,980516218044207988565208046359,310731423478581585657076504,307102136325647616044309273,1481077684479304745669488722154015387032346,319035328303557555524547226686250687259,168825992140099338964572189804229565213,307103908510236331661466398,4991683760158766782167377419039,2613537409462743491237397584447516939524896,307100366302907668382489377,307099775862982121600981794,11329900260484161721854398101632109012729142052,28052081036439815010309272720713180443477947078301652053747627277231954725,1069691426925276478632840239911,2177975977126149143183106119928233918470952,1481077686832242582297137764856648096291625,180795615781165130086607510028566928170,265866208472098048201201292958958623531,180795615781165130528824955840820845356,180795615781165130381827477201077148461,180795615781165130381827477201077934894,180795615781165133038158619416132885296,180795615781165130086607554010105551665,180795615781165130528878979239771380530,265866208145285504607391823870806203187,265866208145285504607427861463918189364,180795615781165125806224226411555855157,180795615781165130528878979240308382518,1481077684479304749297151660751038913452855,1481077684479304749297151660751033544743736,265866207828353509080889492815659670329,1481077684479304748087340397420874096974650,1481077684479304748087930711245628895599419,1481077684479304748087340397420866311559996,180795615781165130381305026650094967613,1481077684479304748087340397420871680826174,1481077684479304769848595464308954040113983,1481077684479304748087340397420871680400192,2177975976558271400560494489565884890749761,1481077684479304748087340397420871680269122,180795615781165129495861311112573492035,3307908781126934531351048035140,2177975978505382722511054544020046353013573,669741501052793603087434263608826733370182,1481077684479304745669488776206011840895815,289791906470745566143690815281185594184,2177975977045296821475761522243345920301897,3486156429862948599618776079178,4991683760158568621584748944203,265866208145285503574410193336183298892,1481077684479304749292576597932206823938893,1481077684479304769848595464308954040310606,329669314529125802308349581039601457999,17841979226555030792507643574481931786946878288,99393441059059558270625152657026544856517703637841,1484751216707697327818607686333125665321964584412126034,99393441059059558270625151448100707227490019449683,140904982957844818854110675392664804180,92816148805358485598849283916170234143236939520853,35537247895951966520913191889476438,26611551471291587848570910898625367,92815613549338165283239806911879294948379153341272,904032310123678654648714104734502730124186661442263898,957909106482239596032237279428649062292743148188506971,11329464629925234794331211850185091446995000156,904025729798185958063194748533134729157037499523275613,112692759038186976157081186305158918012117079524572575625124702,1053711263092479914635691972862037320771171864291679071,107871944800631297010260777564353601807143787185083542109526880,41657524977319447509379147341180510025884494830433,1676260544721728074391595157166590254883226663133911906,1484780446829603364548063131017383164029153170867788643,13069882286583705783001436852048250350725686702192476658532,1508689152025540180734988975487360070122506086803479397,3666970733818021175494846775293630853111798197378264109411394165775208,101247788698507840752970481913238579829062753855411125547178857,66690577303360200516638482261790904947753847081882024176360300,2608810272578527027584263306826887319901186152956356862235609806636865549867522925,2662071610076708926594821671023014457982558805506544806085820684521402221955174621960229320453476065342963056877892536512567400569710,168831509936067657213160416713872710511,615380728382023734243826544,20384264162567628306610576549600668266231765873,669741501215052879916647627000404743658354,2648463604698016819374578202661668431648409930377264733043,901787925658172615753561432047012768406698027111642876317965654901,418004362619582039682807994919200539140098309342470826775886044022,2177975977126178853743753803146270494694264,4991683760158784831758849022841,3288119874385482509203531799418,2765985240126242700120788442152336494041979,1921983935365441814892974800071802889542526,70912369782674520672795664063962204208562488434167249878752131,20339662688789892706608560403633815681950423942,1383022527611693805351137878075387687443336,168822178442911411219633093709824007049,204715715824816203021845010916611595148,307103908510306700405644173,40891873363220617461502956278684558,1481077684479304748087930711245622452919195,310731423911032703000910748,30830530399283614961624373072927645,92816461053883613476707278845694497310658162858910,334986064332213170847234989357589732255,319035328382785717596954472406549666720,11330134395357178933311442823592678186934508450,923179082040866626640668017855162368116519920180332962076269484963,26936278010966315509361283783236516,108679876692239648721523865271144834058434118488497180722731941,11285489353472046237727025467569829245357661094,2069085623280707225596061920859815918607271,26936109630568790988305232090536872,28052081036439815794976924852137776532576339145461362045298556182982663082,310731423766882330552966059,1807694919013887383122726193660300782640044,2700649695394573077028165942005003567242157,36997412994932236667391087615384494,110289389329015332261563622131078007598864527362678055051729840,20771703161649568810587267012697009,170161792300235685547916077430778272690,20771703161649864030550040403450803,170161792854836449777687389276884376501,1287150349333705002767855647148400325290038533092187062,146161493867485650216345417017027002715701225462711,170161792300232058770637412725340183480,168832483729413119445693853415784782778,20609394425247961351347231468231611,170161792854836450515701271814878469053,168832483650184956931555621013343378366,170161792894450531034783485292145744831,170161792894450531034783500685308533696,20609434039329218357397642998127553,168832159131669985459312146887133305794,20609315177742633811028386988891075,168831509936067656475236610569962200004,1393965402523461400485996148545274001136581,170161792300232058770511305335214382022,1383073043712051426174064548871602334866375,170161792854836450515575138034594552776,170161792300228430812406762348499377097,1383073047606323604605112721357579065138122,168832159131631298061926803112481201099,9318686389029642881836388223280478967820598665241574382540,2765983910492519486506887128226333421083599,22123722309989984866267089527962498391608925136,168831104228478643762339287539533618129,3486190280671143353192761039827,307088411101272272844266452,1511636269631083233860247126940818843490113893114190809,2221528797671473092243369270112294766648282,168832159131631298061980874897191017435,20609394367216569864181315249511388,168822178829178927507731932533412305887,40891873363218994112033059436665824,40242766921588976751982916153121763,329669314608361218967845431165408779236,2700651025271695108202441393321888502422502,24978190467495476760430668757238696766329658343,28558900523671823951052871851023336,20608176118145094686557534516845548,289791906777763158809924283651164085229,831030827713656390964601082936944334361472898205637903711682173935,43567457720965612307584063237168113,1480962036369759653480730837909009407908850,402582038136814802204466165,307095052920141854283799542,319035328145097603719424473507422936055,168832483650184956488653586268501777400,22123722309989984925687002487841136954369776633,2177975977126178853743163345087556204534779,110287918133293178584766194531722280753596253279294307003014143]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 106939011148834398968960820389228906207773427766080668182003165659378742314936642281402926729968506553328297304725346601021392133687252733460061705115660875455766278484401639949682231778107935701319117228215986589133665046629036988838717114886822118866142620060950923845821731341682138826830491191941767171586085343880108656129815744163160709460775547485281554037626002034381477267406924626720726883675251144060246807199197787987339402187208198031591470001452206512911514363617144667460754453384593123445680771242839337764214801496398612029643835303024869785207462894791178414872048265264028157469023441589551714325815138867080131825533826158395980876611040189875001075239965585233472164477657640581880705566479142728688414453812229783260616419738302997825250890625277295525915148275372754283172410922949487337547419239562170758389585725909680582502676635085379879909461665471348188889767771681944069247643051656915899987737382715543249408759468387540051834585587950882747609952744640633968827830443419648420180541929942035981628419713844141228708551233844251232419658263821453035549616765882875829166334252823173881112974566895175588011086013765061043259882254787786106861010571051027432009066646821715081474890551014880265263700864148255706987720088088618730615062791854600396325808123474397462653932136284930416908933990950704964929418809483140833287029453500132320251523541549326530616622038565400575302948797854497018901391178768104627898759997863261583500974107959292480241218797842314410656812969472491204417836082490474489534607714712175177214073032067417183323762960602167819746685819252719737675775556341799894486732530118677970324657176382607346359484525133307120466324715263459866445526785633428287234664271825205023761504221291846339545430379897649370582872090122324803085579739945782261279869928071147166019379609490668077090382501813421433128420773717342283773885248456976769446356886768240301510118804342853873564991627569779678560941635753369084632400792385926912596587853101420087674216699397383300656695719727633955410337448915105937802978775609679908143358838598556164288684201535325021403575777361324056053986122226194564817986806340008965903109092335291991752585660875910127998651085069704153867287995074692712961276433950804513566439908834597588040928295111141462453699757774962532646194950111596941570978282064190488961729652275256261777846226427745265473684489969319516246624426275422100417611180967091609926494334082248751613677380698256043807224288241823835685650695990039557734834762671286486686578275615989211364779276132459105250472732393143192048917787957450357553738502153533240077534220211914976796634499710750148678689361100674678491020755682120394303461899028676716705300922545016753762818086852313407617030103576367876945111490899105510692858262795376203853121764834027209336606455304251047963977781317046841521722660072005338278469265304397013343512580701899797171658693928616215414548094373850374375275683784630532032605087137517873354367727943815656746388535560128478415019049869094499626244465680892592761144595350290147199880292542292019571757214435575745464421987677564992673203933846451828633072150757947424700038529660303716175918582074899755189644874627083470313500302946839386100030880978096777636839560199883807775445747040539694104552304043037636795559123773640757595721534601786694388945857770528879954952984010890712710534978107427061361304122448565604821066646232565032774846129991889510808743660524219796541784819100151914246375073256330733884529214017087614562277693668857230410702119322179856396492600703601398948446975919664161470326344624218737315344807758023703992704648549417652921768381544849063415423279024458295290509715257718700412715189427975751894797369264526904218779153939478840535257002903553185209745560930616285718647967190571184241124550631669211748995823861157086616699272683751087737163477168492389515032954115763927281342698630684542012603628027810257591354812325534402822755472989744283104573958674857785103761391877214376504043511222094288147315882254459444606304126096040444665845241875808422100572461505279396490647066778713691384507178785508933576611510531524349125584452871263750388639728581948614936162450353961361222630019707931448311856)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11794846019970925699045944810016972223140971619708198984705,51428246223543670030392092219824736141116928878674543526026247,1604378042972228042581206238733214829042679740347587593,40891804032533493234229237238242316,6228813244119153518723571763990166960690552828405149965325,21371818394589167114465627566524077961508030739095409663681860437283366052977172388880,16949949423931204310808203841273635654354770962,38944762041267400769707977877265427,1393965406093264544066163223861762593299476,1595444614258393909826642828961561275319319438706187291,20608195960244572075518170858789916,20608176079459025755046030674500637,310731423910997518628822046,307103908510372671103310879,20608176126610970003109259564555297,20608176126610970003109259027684386,307100366303112178083699747,307100366302975838641855524,307099774854175805069990949,4714346501600092891179363769382,307104203658229471944514599,337644682632591943587376195696091601960,41054112835426906666435144388090921,4714346501600092768025738386475,20608195960244572075518173006797868,307103908510341884777733165,307104203622125908134861870,20608176126610970003109259566521391,20608176107266976171547088184941616,2744207168643302652971408111696376365980722,168822341306323534147424886302809037875,20608195960244572039478378723548212,168822179037181870983875890210017385525,168822178829197067003412881494683950134,159315008614364776814984670153079013907062977076279,356253711046496156823147070469241379896,353595255054926325077339456348680690745,351601413061248951267983745758260173882,348942957069679119522176131637699484731,13167962011795812623322848012368305326838344225805542988860,2983764625484199120498679054606510600363069,356918325044291887705864444377319971902,351601413061152224214249216136198593599,348942957069582392468441602015637904448,354259869052722055960056830256759282753,343626045086442728976826373774516526146,346284501078012560722633987895077215299,20608176126610822519241858456263748,168822178829195858077647318872165129285,168822178660833594145272557286723951686,1383022527611386786549840828782401555536967,6228813206115516428318190507457458707338423374938097654857,13143442065967976020236445921466012287449149139066489805898,2744205839009579447819987535072777515965515,168822341306323533999850955709540113485,2765985240126242719469357084355943376755790,1053712000310917601258002351844624578029231796629281871,168822178829195858077629295662528207952,92815345907744629510405947224286238669395466296401,20608176079459025628921049973267538,22658951087114342696417313383865929538234883155,20608176126612298294796551163485268,168832158656251441906094482933015256149,20608176126610527281251490535316566,2902096847280285347525878434293741628005463,6228439048539856300174950613710634472775199605318345661528,2902096847279968426410979438385129897172057,168822178829197067003466924690212297818,20608176126610969985094860518202459,34015230206426757539109921583113947483507799857838766892163940033660820572,168829724915679613270423971034602806365,2744207168643302669894155436573787311447134,20608195960244571913355597045570656,170161792300227221443504975584578903137,168822341306396070434579637588161109090,168822178442924711617564414644201725027,760307501042577265465805431066695649136739364051721316,2880318775797028364749323463509496731638885,20608176151999740110312221243645030,20608176103640051210814790549347432,168822178829195857339759532720589151337,2613538739745424579162850989144065534467179,20609315139055531699690574008163436,2744207168643302652971407535167454341635182,3424326273684358432994770837846557106350350461489017187192628893031537,1053712000310917602589583295332211861532859336089836658,2613537410111780607016731649197851451202675,2744207168643302652970964867352880840842356,22658951087113774709644077736346303228622543989,20608195960244572021466178969312375,229800991148312301051658964156659840981027527783308705021558089090431191489656,1559526750019393195851834950636048182742323980616703097,107068475778495224133578667242960780544398715019149639415864442,11330134402671097382028905827745991366681697403,92810974297361477849917432359441111885541865004156,168822178442925920395665954897480653949,92810974313708989005184663060406084701482274364542,337644682632554458769553936689547058304,92810974313708989005184663061734394409768647236737,760307501042462914639459527770323053570053829772287106,20609156686355804385855452085623939,2613538739745424575543009776347244610329733,334986064332224049113540155967673343110,2765983910492519501018719600404085436456071,417983469899142690917182318765521688584947288761849536179060448392,92815345907744629510405950851358845418462343240841,20608176106058788329797192954158218,20608176118145094740594132438523019,1053712000310917602589583225993061666236435252955618444,175401428183083481921464366653289968014589962919053,20608176126610822429156669351271566,92810974313708989735430636955708794009463237483663,1595444615061487522339042396309241771952341799705615505,2896652339551280122075861096601759134063762,173930024905993409540107294689255032271229065501843,11330090839215835893551673057270585455581994132,168822178829193439488084274660925250709,20608176126612298258763356098010262,168822178829195856896929518187463285911,168822178829197065232363246062506450072,2744207168643302649344630436679706728078489,2744205839009609158382258333597701045623962,51024525230059290063770277055304643623489486947939633202306203,168822341306396070434579630990285905052,1383022527774170988642813322738552854781085,168831509817235082633918801613632707742,2613537410111780607016584201363643527208095,1383022527611624480710266062357699545570464,168822341306362220511522323987220569249,3298179350409077466809254386851,168831509619140497832226012390634691748,271182714648640091909936496013044620455,168822178829158375916372436419602455725,168822178829178928835951557833463602350,6228439051829171724382770545762704859533229563283960339631,200601493106978071275697255293291165884733757070514,307072276341505402812899536888387738807,1053712000310917601258570378163024446335320839930944700,38619926541107075358696231353097408,168832159131631298061926787717170928833,11330134405991652035730868999376262190250597570,20609394425247961189200049207188675,1383073043711932580302482189460035733593285,766340586314026479831061918922979184138391942430596294,3486190280671287468380836633800,312388782428840805126318186159338134731,2482868979834847236598584991051151346900172,140315486648419207289126171306402368880604685016269,168831509619142915979247334008960195790,20609156682730503170982401571429583,200732819238884918937041060379882659024,6228807261827754909090385728344208312505380553343490235605,168822178829169256986618731030288374998,11329720548190622806179027909289054447299992791,1382991290672593887100796952488782535892185,168831509767683628188111388791127153884,923239952984569863971474816998897052465516207350794764186456693982,850776880660347464263886541157929466984176115366992406856815713504,168831509619142915683739123267231685857,12359349206360820404413345754521984799793333988055610825954,60962101421236279556992663403099219376069564768280164340617498115649969383,760336735714434302746963696916766083476869923395804392,7405778778506739368453692110150185432714586499978715471088,110354703344505121833886088583311677182776329903347,262608040642830696723410813375881367631607940941459373695722658380884129277712786050358519,20608354416571813961219041644518648,20608988302330026630411814737288441,168828832142977017508632364917365153018,20608988302330026666449407849274619,168828832172687578894311466485787073788,168825992318389304531473313592840035581,20608354416567091306466213428993278,20608354416571813961219042181520639,168822178591464214605334802639930793216,168823639380556304545369207983657196801,168823639380556304545369207978288487682,20608671370334500128080759590755587,20608354416571371689749830440066308,20608988302327813021100954394008837,20609315114873620439880902889708806,20608522789722129190483489150344455,1383067730532279279068956363242582162545928,20608988302327813021100954393812233,11330134395358395976933745398700750107971165450,168823639380555094734105877818840718603,11329720558159832774584032319299519914290715916,20608354416571813907195642693983501,1383045793158656646301904133206247880301838,51023814152119558121626780657577918536316065498972459515354383,168823639380555095324419702573639343376,110354703344505123294378075057919721718426835852561,168823639380555094734105877811055303954,20608354416571666909717002950286611,20608354416571666387266451968105748,168823639380555094734105877816424570133,11329720558159832536891081115285694593410833686,1383045795673833911615545892474929016675607,168823639380576855989172765898783857945,20608354416571666909717002951073051,1383022528828856267482584420665419450555676,168831509421044699971958292126598831389,168828264265234394897002002568337431838,1383067729396424629241765482611514001333535,168823639380555094734105877816424013088,20608354416570780943550914446630177,11329720558159832774582823393461890886606527778,168822178581595755353934316273976745251,1382991287021581874521524824874190039686436,51026070266955068987073867672379911399624577623473592547417381,168830211376556345457056456729799695654,168823639380552676882484662956584639783,20608354416574323240859218006023464,168828751290655310164034680029366983977,1383045793158508087451970493742538407583018,20608988302328993648781280114384171,20608354416571371689793811978689836,168823639380556299970306389151567682862,168823639380576855989172765898784054575,168823639380552676882430610960130776368,168823639380555095324419702567196663089,168828832172687578156315582953941376306,11329464623280799003302975170260316043903999283,168828832172687577565857524239651216692,6277862084180408192324906044345088007162845326799383567673,8141376650546379177017126190791409834591580829625416588604,20608176126610969949066064036109630,56449927384343608192787326832836773119066589843358324843715907,2373978623799004117017057022099366553984325,11329720558159832536859646091956144714216086854,11329720558159832536891078458648250420499291463,168822178829195858077647318872163097928,51024525283940470614907556452429572892344039496892629968330068,168823639380538165640452470120684854616,1383003253805685599427599785564155706350937,6228684518705658158288436848347000794999010833151527001439,1385352579318829488853103835961848108923310732003051818989066538994497244938699688125971668323,20608176106058788329797192955239781,168831509421044697166864104059836865895,20608968456598753187168392852807016,1382991288968633785024853085586683438079337,168822341306362220511468274193548221802,92815881120133029504829650870462754300314903649645,168831509876670716647561324345560538479,444337255002009573680537873754607814501278412123529178248613305716,20609394425247961297308433986297206,3288119874385482498208415915383,1383035822731674335595620012514656328621435,303084592433386069935096604523296595325,168831509421015682947571661931856043391,168822178829197067003466924696654749056,11329911137556770129899176153289066099416407425,34239074626770975269766216907070850,168823639380556299527746704954421026181,5001584849780512965636925627784,20608651543948696165912786393636233,11330134405994167371475478588906743922664316307,38874059575329151975818666486375806270351817948093265246659316097417846171,168823639380576855989154751500274376093,168823639380576856432200868437105581472,168823639380555094734430141391131549091,36749823655782314679717,5397725662351834653604645379502,51023372790408806470837193371601008368430836106517907599629745,238730696710355160904353159265953924860162066194045494452593838524095467874137507363298738,20608176151997969439115500965109171,15577653234929713199536579652263352,168832159131631299094998499040434265530,168832159131631299094998514435744538043,37971137020589300609477045115297212,168823639380576856284626920254334049727,168830211693493176391761420719984483777,901787523482329777652721008407685687136652964598329464108174122434,1393965406418228806918339477766406732684739,170161792775660278305384639370752433604,170161792775662696747319678987807497669,168831510064865411602769660455826234822,170161792775662696747752024552035065287,168831510064860567191492982087199628744,170161792775660278305366624972242951625,11419364614695285817749861406318738173408484810,170161792775662687449025648777174064587,1393965406418169377329250675727937707580876,1383073047606739603234672808527651596148173,1393965407067295621169210801809392534035918,1287150349333966350923358705498887447890991694124326351,1383073047606749469278286647425976703131088,1393965406418169355568585922664612562869713,11419364609378130386273828076042789333239242194,11419364614695285817742603718825974729155190227,170161792775625211044269903610376494548,168832159131683288365928584448145104341,168832159131685707841007392982501432791,11330134405992138635297992015389345466542464472,1393965406418208999880219668917818047864281,1383073047606749506759709421962350764236250,53009887715798469760836109319637016849117256227578459843762454393581510107,170161792775655433894107961002125827548,168832159131640971239371076444197625309,168831510005409222455956671500292333022,11330134405994167193195187674342793221400567263,11770332094436563569597013094417703052094450883080255610336,170161792775651811249224234569007898081,11419364609377643360848079319953484549623029218,11419364609377643539118698531965931910145154531,1383073047606749477742833456155006065974756,1393965406418169377329103101775348031167973,1393965406418199087894768371531368636095974,1383073047606709862450584432903169778261479,1393965406418199087894768317426600456494568,1383073047606769283569961373962340437204457,4150444437889761735960191288918108517273826996869520983496330837492479267991625194,1383073047606709862448075675709148501646827,168832159131640968287387621495626276332,168831510005430982825057426491041127917,1383067729964490645157221452283047258365422,1383073047606709863657001495323777676353007,1393965407067295621169358375761982210448880,168832159131682076930883394836155080177,11419364614695285748426424295234290076645498354,15421779813721845320296742663059403619000451153714405679066895445901849269409535237619,1393965406418100030926238367416631757905396,1383073047606640537805728120461164474277365,1393965406418208970863343703110473349602806,1393965406418208969649695480922604859563511,766340586537137404907276727553786761824048171827240440,546332624233171130998039108121813316994567029493181209787223875065,20608651522178586121360400470973947,921533578488964276575087278977707746441864054639416071296141139452,10544329673606268961524160539388288834926063908231002168831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12750914665917447258443629335321320490376055203989448641405887065970576402058271581024231583241790336549824137081993529283520542937917672595658171086062879398692561751347497332136522729389985680266230914880177298338246689467888516375535722263407349988344640846277646747186761030722557534992223173753856046339967068715424794138955978798379012959297053323432035725952035106330544876243414861788470963526385486864184808230739686831412174800711503660120957205107806233290275532082336261901630866807391547795864578880589482892657039841466834372523058423608547155306032711625298427592818693650496617372647918453552110628978759226828525241024755295054277822490709340637861404057260347392919499829306334139585480022417154696044389036356258849515233157065647300389029901851511785233523561544591159680372385713459543062170019077945050065182258784516406945712129831100885487777787168787361348075070297213768284339139311592639980117849499479904332239509211007318849223478652193299449359034539845877093186282808760308573409453445918740356055644562619318231337451043358980575892264427280701937785067547995023600253283313418510759344626787121071051940467610756418680216542768098337396318463967138771327415033828154542398120557266008721346764963501938627784711824439648425245317047142279845840303309369747278878736582954006731738593170141584605585850043842659231270390875343488058074040462093631605089902509158175598650105014954640302411776090425743917138314307801126080921466136078377698508940119791880435795549123266965137732565496640870465375837366147341330008945769059410012633591420487171082713141877845524454906454683919791099595393734671616142214939151731790761891188482387380406336814457120411127845273713035001294096687059408021638384548913335491755327403747226566128160861777418207423190753000774160243420073419330743409134962620387250566626211814072566599484793072996724290381265941363705873404405735769393867927707203089221192564161756524163093019366147123113744619916286803065749703009791161688358448185956403191593932606072306739649068728037757750711652268174280984091898128915161030106915165419156181078960786624448529743929408973510921326411355806301376455884596789508147509371556285227838235117648287862889780562193303014104009558810421848298176920604577081769794890659077684094581356471279135836184232384799076341492798115202496093712351348441017204541800633430707780511436895942871698389003487182236844023760113834523281558661281379941668062981551952054164891039514573449047423313033188143731899733995495055926638699158732456433404506880151257009181028076118170915239766126506409247106131586373606940960122992813469533772909004589971907250861116274870628736433714449554934542044300618874425761586779340909889781496721440920122483309839787714362577182368466489266659006944554377767510048864286236842990346554672597065885112070890410629446981300440411904810287859659342055044288887222337292784604671276435472490114690203712051466830675480312306186902556620634067041044550607082032322771287977077503414959465434540004385864794023677939437009348060684250776750373353937845459179431380959934951738482079883566910671506944089312432409566469309274814397822243786180761025101306037198757581970934808456920628639116891805770572471525471439032763826167190033830368154282047287358710288564719951845803336702132970251061115543197919927997984239273911244736661508248499169737531330070049464609621623625176471033308513945645700192196168758578464543810352878125783194098559980881549660802253985238702745349199818006144877189025103630402873770302232488585051966241344065424824929597765353232213955827193450163161809292919327880928689260955255910578439518749988983361756536902191388887916365482324905176106633910215366528049088367482923495782867122736038243483726376692429858373900513498112858746373609590071117569710025836946127387920999126498226152294221521853372671630431584206620993169332824856011359859355720417711170574780367793263515760137897235418348820791857552436783780744518674243307796066007362298623965683694419248272338942083327138143654078723319111348801612398997736587735746241683116069572813686986485552698383103760265071390291499878311022941888388921455920895426669818192212341239988824817032738498302591398915479506216310444616974802458524904303011825853408941544777450677)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11330134405992219745072539396163021251701612034,33998588155431978111721334023611676822704359545947422796152298306491991656819444817413,1436853423324422411108077908271940801200017009188675079,434248607617295192765168567333443747065701947359085070319248275489697653202454,1311161359510624735540790622619434290358677816387182107,168822178829197067003412881501126696476,105464627487692934836000157299251268680362300440429781463408159,1383073046308249389971553388144559310413345,23729375882526363240018463801232004532917050914,2613538739745662274538842996338700562406947,1383073047606640537805728120461161251872292,11330134405994167371434370683244808088128495141,1383073046308249381507744485286440185798182,170161792775660278304808068663527022119,7563101007879119864612263139515946385861776646295354458602795647770155,2765983910492311488401770792047566874091052,231612230434335907226975926377024018977515357589565886685525746038092826418737,229802426900295098428379634962371045634157227780070194149564356813427861626420,29141915924867103281238253888322395352012686998246486941803886154839560780986568941117,2613537408164580138876085439894966060850751,168823639380555095324725947350716816964,13069882297180395736371962336514520817151763975161382018632,760352448953545230030976312607759572650405272597569105,272039155972581397014781523,168831509936086993531975224613552528981,307102727269976308743282262,3424120585413776923993557555572159635526955453063480105154765534633560,1383067730532279237963559422366421990514265,307099480534932944805305946,350923655655844257118882007346565783131,1383073047606709862447632449448221206912604,2613538739745583046376328732018699204501085,1393965406418209003504488424676847299075678,92816104192975728103213977423244195063981560733283,11330134405993599226305163542359062661008105062,22525135701628028481521897528147339686349381230,27686055507051353497643337306434215351598586473042835479563711641133137949420191227507,11330134405993599285735957130122426039106182772,168830211624147979058735847855746457207,38734209426863396106198076804101803863545326182008,168823639380556299970540613720418295419,27748455946243504961541207388528252,20609265654096875280908301063560829,168831347785746478041914672827089690238,204985596545651556892991489887617775736952730689155,168832158656241770056581505556802313860,1383057090379606894246930070227811722108550,11419364614695285817771622071071801498553196168,168822178829158375916372436422018375305,20609394367218046000085551873400461,168830211376556344424038788602064805519,307089739609251114752679568,70000501373573915412022845266424152026302864518766051215249328880504269560598166925657965804606987939,4745368618984986826663359083466958246087892833975266028317033950879398,30598917594036289467738697202868876894250470064440695425187324255104735956092674514610,1383073047606749476529185233967137575935667,8632008706547036989505555266311164543215827194553369108149,2744207168643302666269591605037541489516214,15421705701355543651226090589294506924911941295910333398206242016145623724023129448123,8478172369389926764840510641018019194232689982576491171786300528919950041286314811224331490172604,56103865401531804655027907192435973844542141529175595866461498721963515585,766340586537137404908493939552859640930240510821834436,1556476960050412577033356497260769875979737293941481162,1383041138994461911617229699588575388376780,1056676652769364724645986998836677201592799006294122193,760347697601216817178233418765336859899876278008028883,168831509698358987021345889108368039637,850796768504846198314791732371800909804608034264453531607368834774,51026438107797457833998102804787388999032372554033683589111511,1383067727935932740709630390249251793280732,168831104169051469424898475055798165214,8656295153737570329529639668898385261459653666663871651554,93547434852786435526173436605307291697855302606563,1857994653416267441494792302519498941737298490201025594128451945541591229083507344507001315051,168823639380576855398876926950896967405,168823639380576855398876946743985315568,13143442065967976009347410179995981456621161701249907039986,15421216496050403059223542052972975465885702843655110085882501969399530453478880157501,92816461053871648802023700543814387746863382798146,2384867659540563291621890574734893403283290,126335341702689973636810573075747021439328450222673382848070375955187736510972436617994178,126335341702689971759427723667018412728537079613914934834984452419034405414527633000079327,8478213112596433924095499486240766806926821817882043610725842651727840393546042525608439634305023]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2806375446382673658929562170532777247294099526230180761083881651096280608769003168624074245966483071316785054255550956085092667328190398228233225422701507750443349591663254694149010273376418127353644645223825416839931442993812597433724134855507118255598462114843709539746635866212027950169273764197930618356384994558125338698607191168968649676441823877557539856480698958187301454537499056391358313126387098446190256212765034662381576846580047546533275985086054019882689815392092891795598892833893517101867827907677453800479691000035846053258463246278485924953908966033126041302774559980839090401063636245368604969305424762333569869713552381614755907085404693935755081889441570628453584420682472318597313769043121003727532163118926395522099886500378060500857390424856746900180114376842176727102846807715480633014814010244229954783812767791030269483420822149597531379538496237700762202590427846225194979122599579594023506703350448187851302039369302475013893752371376624802085251627395561001661244954401393230665176064254984230578478870482110158476753462528011507414444419905861646792952350666406728954840106740672940872836682756023271115595554164725544424355975367639048909014784866722314691645098313406911807972081689544502558629248509083749990333960482240144688350273700333798644997925180603632383550425678699482280362710336824944696139476656631519011868539764602655997963490329722918455869733407074287467395448729057245948758641897408083221728410761021508731854494863484521398051145041644484302785121541374668530922441461500334949819815372985779089373582387971004437807790703949467765499266885956588427906805613384906666244490868541392777147589392816957882470600688831329328683887138081366212578786865394220754606109766105899002341010368401276752570048103356244056358298151466349762205992880545501842973762829215346521246936569849154250069212373331077671100978207735451802769962367763399908621947367996123757333572955871042133635935336623900482030680393274649151163138065812883033819821493193947666942142576112694777334950234219601473627816481092163774928677396024465594104942231992109044113612062030326670298390601812596415885778939531394512239698274840406463055201001875997237057321382463378904263712603744020999781203696984828918401098942371081224180328183151975282547136596792028868176141284644433070403962323147476759878248597332270689594213318845110801377620143577276426110002956885270305159051269246107482490065957490740157378023605856851272164520973980754159896600743982243238084071428706303123204999959177497264293990826843549262346874010292259863614577245264593491922806088968187357830366923295812667967452743196896176646927794590280426849268609589928586928959653534133618329294415473369745129892176704319088772144046098964540542903929270842518681198894187545102654692163239457589314284901041336606218468633934988515038669025651368890423522027835586410324061909131999671873995565185996467897122812194341856629392013505102289509966617793647038960583696338127884380098004807269372346626627306400200560546819906003864203092600527008240682594989670575008363463751239420)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [334986226641028148648544469576504188938,750416772296113965145472918410902535713010972188398207353446899741,37078760484187058052609312118743092,51026070278929518838568622659318386497773141843033869747888246,101247788698509668388378595238695817380361208731678227821240472,101444192836139696162671030631302046829065326597806864370245900,1383073047606709821340022169600345378332955,1511636269943413481257941817030631624157897049224651042,126335341702689976618364991594645852369149997218088752510189827000760372237083183650284016,22525135723561263947801555607300730722171232759,20608354416571371689749830439477753,20608651564503092277189233121599994,20609394425250913028436433059848703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 107547931008192379194334306355041967488758047462836824281192975470640149636085268935720843028282891995293387345986265382090751248278262795202200165453629052095464565806488423361740872936153069229608396949738756757039231292557191183384366959635104693969678372486081494345571049913968927698059615336217239664437495892503333955374369541220002270991772157435139785706319627170751618987651955357276155666782007143150451717487216949381577887795488789493565490001727296449753145295997418753901675122958237285810003426715830284452821559346055664329588791028940580730453093865949799540406559089330345227429496361167617802429020740494781315846438794807453083730386790978591770730391779442995112038904049225463473107755023317565653378301679028906571760934793263009042534340946954274942077906297845010596929754128854678347266639769903783403259133059559059115555472555320388504116822392056203012158479642040237210751661059582373026263614631846502175322416055484719485175787064879568270112898232929024270534564368419394164965593533180451256492309611741563384242557949105211006061728104526366969573606612316569282403219027455746922336776109365602682158225419698967794412332871608731583381961753342398561556804667257806543027041716043222727242011577331870952925213050592728461254045487152511078120266594939034140874848432794266321056463392571646872940240615723739496380835002160695912024168584343112599568335065170938548293002107788956409523211356004466276128622986733059910786242088682194561458367926858354216806641083625908826164743981028001098406466692848580479186622477664668212894585576735519722628273099447420633143486319765509985194965444890186515209791141139012875865311476417061502090162939207675741480650159375323190050318493489456158010209661497394021235118063645476492644991994927136018968441487880959174842987850810589248797988024870609724088078462056479798526042807454203044328916433981346777515343514043462539563175273029295933143022479622975098713932313951915744171248837886347068769801317548419006234459581981787648870645530575713003644220161640294966647841925097750945250307177429499946013816046583426403218632280030005620873663854938258684552345304867447804968771014004951686095596778209756246065308350598455783961064893602872384702027247413915883707460674999996665626827916135486218029209046425482014819082413077638917227632241717444223141121346683092431561370981180115928271524322731485719456488556305405370740061560349770367954180855139719431282960881800339322389103652182817243283085811369560676221220644313451717838705456444066010103592236603115721133721972843089041305838157414676754119760963385598277764886612360437917492895936146114150705818724208192064063757501440769114866253810273229185910659922171507980193660457533331793174093587634849566199403975318478495203779374776188)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [760324676095552307933519574645519109426125132206973524,1882472718790744140102876059849907923370152440966186989318262924087350863224480349,168825018762728329104223447687038804577,4991675297235271586599498719882,55659133831700681153394879772819384791567654661212797133099648275320152718,8656295139486635824299925494470059635448371591348335256210,579268630247295560024167690101416938516384159489703448699251991187,168832159161389010063418160995292095267,126335341702689976618769407253314344841515702648528268130521090959249550689804363828929428,13045362368525738655159926572459533236964715226945477157844,8478221264719350075060415864660120991120672414740309721991166293829568519173614923428821167350761,20609394425245008719116615128490988,69453588600580915814768935921960809529287481580088842859112007348312699625075084520519631162874897395,16822755887611007639043709647211513448646567334307880215427830946379762152955748354963511328908287]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11047900998364496301151887400788738744682499379129806705993121517123674679201488878016732552026738989078653412471878633428318791917361712998560756830941103033954894709500523904005033545665105013827220891640456670118473636846872684557731986647516895757680491583019128960417680401712276268067253152367690805000922266759821609207699069268473278801045290334289901982130389947843992715102431044927062285060891042854525537850184488642296266448462114242477649534273089771705913812833385451620566700405365991785209953453851112251646648378255373620077142049747487226067876979111557341213339899238984661221202954553413424939433751234959237485282215181972831279305139165618260678002944161361404447114240716495381368332840129685912750827114537639333877191875743436864235952423016502374575749089702152969955184196132215389659266612054450823109249012421958823371575843650603422039448814222549381948815813963999199119508590754984489522042752809395973122649771565198311019992168761039610553319185279765288383031602334765811596668418969055244512094051385780227781443390022150888518365847430279780913955056725144522402285836747683576784753729955911661049775601130306793171867608638912163315745740148649000933961225612473170432712557789168811392938881417757773657383074727647944313492809750238318945146847105479184424528191074948044720429572730902131115459662497477876375241928776144409213765731374177873207970369021262127084414155263624043443924723044695873181903857432101973497096751678473773264471996115354809374855032092849868096198248412511761731755197346359170163749330626709677481793074456954755437297882731515895615386916612989353275458843686650299581155504426590961652718468755659012531736765232399995491429459123634819443231914145064178730106983638416609014574617839016333030447095381390425729076956977887564465546742887248722755637712120904220838706954307831784422458623677207820806405095953251180795327492932132900788886096952879865748019795230616565124454175088329188365716701787732041407687244384220815519666535917766440468069827787144102802760293931298074704067176962226756901536753145757704195402412902851050310746968767781951886723227657039919578965729074420764332472689232401884520361673116645587498788556449808217273147937702017924278949450276322638296113397626265698963096663360400611648900136714239625936108678403496799831363100411605994158028715973681780398874897300804646496061376568232680881083482581921333697034342752315832738461020764054109200719898887755099615394939331775582557785340295696955645314677242577891979842166521421054035258496535622129686646315916322579395518517473694735456672352745709354028162234643947466001923641683169506501585894818507155765328400959612785393402172829267377645817164476601344732952294900382716498355841432998368216880549685677054426827102226964060239639096121419466258486416038)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [92815702692438569613800972872754397482008722318365,539376289617975215878064841638667239713057941109142025652039009821823789790061689041333033954101879412646523458823364,168823639380556299970306422137990259976,1383073047606709824970931699116743842014473,15421794641441647536421507763018292520415526765335213730822695227860686684150999131626,2814984561348525100879254534791208965875180,1287150349333966350923358705473497201521638562667406829,51026143868652514475680495151399350148205958543311241999394292,27098388731363889594259614822671861,1383067729964490613724854147716378148480502,1580431701878755946094407624953704173203978832291636727,15421794641441647536437964817705424614693485412311776345676791241228873406098660500986,307102727270018103070107131,8032477999572977350579135126283772,188998250718733757418633841600581360059688406543320057413908297291288885640288505369535999]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9779630172317513015658592522363895571098608289619299590926369318296756773256400097400464760248200960802912518042415250601886815953868148806734857509695160385276810205303736261677609561046185972683707416271344233832886754256423785062012389921499943631948888190131784346264935954692258077001101805117952091356267232742148822507591896971531624763152411337965908100578640749695095906768264953262385659011688922464268724767147664087814067947595607222983903778213513854694345089832697796365536319957424102546423006073951356429467165367715196217154846178300696749496952341034332675742850610394922177311154664012512798428642402048301386792863184680169979175358219906319345849480883809903368162202962952072385917613307399680055973034809334468910594034434333928638553351049494384113423219642026245227030906688364562708948573572847024051992308919638763114809638843539565571273903107977678242415459145845803975705991327033403613555045778182391921757221863196688866550272034629356154721115161327889784930335990383580480202737359867312271517870661950042691243905956495171515805985557014905852719357768258103100360586617229383054245492163837259578415244837655480774067647085806081642285379312446105496656870199559980512857543988516164749721399538922826540908998365880212609467837014264620767654342293302378441209617019855188636343020828966581354862446378177575604702001629218964324145659895972360830281780480855694066300603786385453010358957966868155923472424324269752961489067724839799879803054979148814470417390701006006122123239644361943430027816827286329270111643372208085658391249698863775262797183969264880245964749164343710166977912603672412023667507324592856142037104798315203320497270285925767667111099178662466192137334551149489518340606066767435000681953693420636719710410189349475832145409434216863844739366825633044653959555146772017784863541498585806500894977147064281072206707517619677424726579282650131332884265211396777188560187277842002702370564350645715249590262143570511184462599304909451380152769132991877516271418394590446185438229355737158079508013202088808300488220428186973688690856272312470907200527034020290626422413935948523072855523971761866848922712513758315994106518780558153775011867556982298000404159221517515582222596061555002876793598508591273045819250676897180187795347286042032702630377499571616634370962868991269427266570088780918771092153193724915079174964130148699826321624900908934253572721292860276881595012835139369133652344742540526304023342942876062469106894520099351361991322936621107017870116153640565216673206292160468838066634419024333850269746582733831440920299250230314291228039114425183066419186517978886452289602587302708063895137796527913782696145789098465123945032561552552760713597290431713539440167790737714802294778484475418614874455188436693852562523199184443636192818915904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [188998250718733757418633831727152257035604219029270554884338358158802797298800562297710080,35618426992724137782085110026151426,220672456268730870334405212414583121412,921533980346077981035793031647285646203027074262365188960636380678,221990000487345073110203508380196447756,229794032812815284095293898244436148610312327075017893354924755950620133926413,11419364614695285748426429017600772946290714248,93547434923573143132652890298731714862598071297708,581529036347038422503892751,1034939119228436288457646011143338822608076777210672323442605907847439935108806468487239280476,11330134394694511749576077289195407963220911966,15421794641441647536488975458982382002000289456971054211331256053063514381862467381087,8478221264719350075074889875814785515548962081833691811254875918159546098866461277109062555772892,51026389088890408713966266294291140798904877153812221279381471,1128900803646213903036765922904358590963655866987910327318681772315053002660822668282200889155524461963259,568963797815983315244380418587330016822468850610025622507639985469358390265289099935781920530936966555647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15897530559777457404429973817811879040916531861232447622813504836687552565982065293670528774873488546694635624012348523130594956972275413810416822774903164218450238101033870726613423598780506066134679866253135682770225767716630885204487244221917297923055509133708744921836713551903017701866589338616046682646382456835546944315067095043123779354824550808622928756241775905471323624011466688951989518126194064600806262877058088820675294045765171638746482063006535242170326845839857220288789048205802673343160210381571379405075087544008916808061447683011018440766124250011635884341796342832306596971599054726325078576385598653982044489363025676491198672319519569911132250745262768005049721545015307977489597020735110113817766970313294551671863380048634724388567839078034732530321493281706050711755125515257699492543412031287435565064309485590450403369160127034531868938801487249025590984241181232260384932913397947525647300212481145580189939624818630380011578099524872349125030102991088807475070201165167379053839631507651080021215878784554094871631448659393226790617975741724353871864917278346901773263172512426656910405761321546303971365314497005487393986268948012922336760639194462707714213951181798940239942220303356742299202458903456636862003455602445235092150280793195546145689653329155316841952086147301920741788065551189194080824678525709425464726424665065130506598251496677963770907036914210063229647193994880537392183667598899787952118951226214304366064243694942146460074260005181937795077186679340906242770073102894058041678681062426760845317252654660618523686606081105782788883109122589650332499200794090658290429284713745882043593481157576477895157118910946790476788702738608861594965551308366069514749772816398232098324558117525448505599946173633313055693683470737044786081172724225168226119704970218496598455679876314170779750457541230853730348567735956528928003853334860860763988174101860182997602633777883767613624612868993741574435981169074686783604101887105303056113554923727455769364479693725840090556279837418666633657954640873813736082918515893586417375643960378550425266086324827025292157176135166790175212545419037699827941311577204405595401492838245637994204356863147773083767135805748398456016906125313575619735612710598265638434724109007262884029549571225297067186412171350392279142185354140872020991190839860907081181516305095199350201063735409145639776398547509789641921807400021818162923735383979905565784133268634263573628171975590373907993642645945149255385088378001606148900035765096359212741556461091467730586851091986535766146666867542102492416554540437763666421191638864333475038215947928285862506565762664130066988490958057395960317994594167811701219726547629385729717611931634153440489531522513353591085601157906929952261221846755925446231077759428160016789478604202266249109029814805534439681472857704)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15421794641441647536421507763018292520415526765335213730624624821575025840167139256714,1383073047606749437843263353948881165953419,271180037132850445646239468687337466252,15421794641441647536421507763018292520415526765335213730575107220003610629171174287760,126335341702689976618364991594645852369149997218088752510189381333883158214863280834456006,15421794641441647536470874908851848735536584795962923355776445958541545003365632682468,127330170300719102237057707409926672454237075017029806184022087561963127090318190416505332,30598932419947944906065354282646835483367349229897135118536616984402161802164150118908,250680054000209266260793119655900126777245507627136903055498902753418991825330409921620479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6168090501504035892192932383466193306084521195871122412863558725085783185536698336608768142951037895652641036282325937959001788344074532972375151254582066781518428904259795491540548783459763571078501901481324246222691633603742615301900347390007524021132811503893977036825851988381183457715009636446823863510591192689533188988472654075123138088885281038241909956026681116248658245219763485387453963850477866964498901409510614950171850735464304705302596924589494818167929795149457324756063638492913814673661815071117486303545688613225904151908772410627021136647266333057833660884991912014085728799851917678158105253970464107762099465454892460380518481283889276243885105613846028150991034693392080896587987154418252771249440579596174681964840361984505932953469319782531596548803786627973072432923334038864658639139398734209424822453256901763764754553141624660651875364612422694451101027828180057997991004603863693157257573240146654876893799086967865407260904955490134747282448525634733470119275829290454600877960159408478237746049438554887768673771826968883785844039855023560780087769575959283447362544056167389427095337851937303272288197806589777580806504184106352224731856628727525221013659559747275440070905625370510760175453556092751278376668195202052809943386718127710897372956645836908645388876853908513389626831391528662197612738445259385605695762676592271239380687449812673137805132456200369859467241293844024755658073488167588350442564333504849275166952080980808915362398103104211996994549938704557729226133994904762890021434837726035562791190013486456074424543201251590999969175204091704793793250973348073843033602036494899259713653004855140019742467619235272227151624867907467238828931788411641295095097264776639246400363196716937132547515085472273059034797372308296628382204939988574584062639388753355323877980938457342111459398364142521528131411174926984158287061885793171585596126739498148088641188660183665264677850488005727552961670711460833011882465036924482838274923755241786699585844830161854636052067969986955048337974696643394866859525212953828020286308963092675242370870520801015577826755871722399882179553552937229333787583341184144287065519317976345194503124370575613846754560806060030375119875103519302485253481210432921161946077828118783970491105224310875564434204675782662391667318722968497444259657759461979459212819571781453004769788691517223360931535662422746583410817559605937864742139354004944865499349960244148860585805935039669854087440261657174522463399838521755996468711994163070008691686113292432370532717955603018765898743609314704149252521095582277935985908197546731678766101760162513221726727101029825597760111091406429817922951157034245962762496529828026634660527479108614446903193574573360224536632644)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6228777328447256133439910656080751703678442857962234325832,168822178997576255159374461758469319498,1882543291191607365285828584352818911183535982096583707321414593584797906622327648,168823639380555095324725953948860525411,229802647850514962555535753640277896832315388326334933854314794412446262078308,168822179037181870983875890210016897893,20608354416571666909712603830004584,610545025103565217545005929,168831509936084580255975376109163785068,20608176126606247006052059116120941,1383073047606769305334315475840407491226478,20609315177744994003200797865683823,204721720061820352868305592093864766320,1677080330746432329493251465503131818404721,1383022529072245182725961725909210256092018,168822178829178928836041629826011409267,168832159131631299094944471240216095604,20609156692400876349932341924735861,33207904660854113839990,168832159131631299094944455844905823095,204721720061820352868215544292989610872,204721720061820348293423014013020810105,1677080330746432341584870682783263109557114,3557362784018204038383093600908690511323103144284459662597806218408490327823461243,1677080330746432330700111087651917596109692,4991675296940123685818729278334,1382991286940432429068355738531046610938751,1439800539547232140996819434816524929330425541178174336,4516306321411527541329448151937,92816104192975728103213978632170014678610735442818,92816461053899564212765663160126558653925433027459,54240387573487496787175033417310524231113087417403203377015685,760337465662311783577049344103844288065475130398911368,112491940960214597294408329058506548608767805791162039990233993,4152249781057953801160878965620518521737171811723699970753362915339146,55661182876506037013546995670945644928334577138466293496175863636779871119,530755921008999692014398352,552516585762063017159109521,5318293178828810115930768190354,5229161496000262736144474483603,168832158893898445368394525906140703636,760348794887252367670543231409188291305200151826639765,1075146929833946601983448098129226839533880224685214717808059174906271818528990732896552648297393701366678,61843071590249229137535914705290910296610536249238025866722359368308140951,3913146651683493073613695660094410712112611505284489677077798667374147281285655448,229801322539978379774482408006407155965364687491665952575225121502007421971353,1383073044361138047464678454717327790844827,307095643396118188314274716,168832159131631298357074708284583652254,22480545125525935333103080769307054361429060514,168832158656250232537318748583636708259,38182477414655037954934932204693685496415680266051188402279534663017773138152517780336897469562965298761852627947,421159148367869498838413736252682803144211264337654555959144361369403614086510934407868525845714464838919361803693055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 80330110575956478319427616615254594571089058024382033637440265167225776010659927858231613626190985422592952392603612565798013086422013642052242595220275271005517717472962516491510134901705221494590363973274848206367810855209108802736513743779112653896788084088712281106301139594643989126845059582068497296725075757578258896942358330870366842077786266282591705794697778582182755813647126562880124648416194883049739715363422958110278699305669411580439171315307775790950890946054298114388288704953037847342487442735983567999272401515023263853201185790475647564242026520612674855489048874944981085244092399589112053680228037699821555801165546251378104852345441611905092926235081465600473963714636986983770675658446992413855708995304359136705786362696422239011180689925381825674762565778995560494392066875698411808739147989924192774894876953681784800758674686208837874367632687395822042946778719015121484028727029983298811862244857071161275878962671468267212092715155473713391170723052740500087217544764310668555068814938137461193042088341737375450726397516227126308695411877740556381641301210859796688072205481032022427079386082320299647526327577236007934691278782944956891201771590456668157181984052697609928481958154186628101265022761084837307020019374545575785117979075774935571976010671442627451310344178231074009006326420369743908783722861946759616133275389755226659834689788637784353805720014076992363434924232875809129288051938909470213875453952262087785764921577993049075593791860632159039554274893053616461860472351540201728581124821880373296746427447342780129170870029520193521045702581720462250946741386868762181444249937101744580859147772664911154438227923002311997677903017769929116775348022755380576217783383330668442876705953898400901827264634263039063849617455041655357116541769902190034069189454148586385348399696650930074029674629293536073047403548472114686667299257519130933767485749636314322944736589369837048797856096153191094964259078804476582357230163319308492936954029398571072830861500015925099848409842906923494233150663794935999421285573009317036144351970276936773673030461250897367045586659864431682503926211793490283951583528539125504527286721887852817683362417195877643161685659743899273758269437013138370150133747111649022806893012178639652491840378806499059588930126939542448907892932490494372360516604704817408787764555147313195221449450635240239293048537812226911015435706603289843710613895977206500561139926608290371843184009947088029323211314249126199996258417900921411986602502319037781793708380201178601523773604170103638213505255641172017292730400725092296602460584822127218677670526431825033087943665420192312881160889364405713124822078005494179395836226380505096320883222577528395257214395587834666983185418423728344041793482725083849226050960039912793806368134820336479440081905559437495255692147243593423991698519875641773884303243639908616980076962666959412610557055694795476744836653868835991082373218137868863581824608047085946795183824727157)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [92816014940973667351456857266075317627760219729111,168829481279119539128446026501866663167,229788842686062778002146220680747396814157533350174295937706247388128478342409,2460580100956951468024008366855168045843067274418590508207576652374029014053006604,20609235879452532158013488750669104,126335341702677311527320835490828722837260810045567682922181211620105625457712142535994744,126335341702677306999640410870319494522038659977907108684666305189784691166356898450615673,168830859918366738665210007631807688059,1383067729396424629246045631672765748915586,11330134405993599226280982074001298719918009735,58419441230665100154095432448034285673058380697964635649709216392915561866,1034939119228332515225421249510615032309929187144682016114058115984616432909543245236372876685,11330134405993599285735956834127813325765389748,774433391252485403766619570787511093209726923557855672434392855350559377664855605776423718703082884171665457958635218687833774285102136218988031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 158040917551588788071141432442160004638055215635586037724155852564350129325949711490940576745914620213528982500917079759738080785827919818365971984424111777855604222258642362496853570531071634136359372531149303620359864642654235930999537684845164263802379669748299419550933033970655898973246882929119276213674973104696037659194323938205325090874186624316056127106255172351877030119437909326197392050764144283315348864487050535425857638738015331426917380116576455206758749773711313849609126554775785539102183889669099386503716368180378823134773014957763417185203209972469138912653594892879382557505646151344328795424915569371000297399848351099546609597491234889983758502342572193698886561771074114791351136891862294298884972056521344717358840429137746516069535023499910585398637224230440473947920112146249492695772013015660050703323161754516596996267882928688096807676015835748689206553709872549480960128290125326080775143838792632895468524699983588734723966698257814919632190108083075143614887476232782052479778346809025841215692886037515247541965559378383860927917281907116592224694068610855984733519845161904689572264991087283660377445382488098298179983019890924791080682221459759856519585251758698703779420707863318610795394623685084032179929108783321679048702983915946308787764999755307511362260787270697039815615562037724191044026813594055295593231521367710577210787939690668669727518150608429595098560840434597806811295577029570149654433014601120609586091188702662562616622387455863671512492627397087811112658553570319458714022248648901989383453002867551268918331973838185512675858528175538706209162242287038795600073327157529243268567919880314905157574856248157751151439160789070713771696821878657027402299764265762426885178471725675727908505936041039478323515771485766348662466547754818988078022968973187998247072550054229030544547156021396698492881278211870580567600629944696471564850346132816549211084241373871311427378122781103583493751373709361471837084230392859917205184014790529887760271285134874436616494235652736943737615352320236563282221812535244593595712674804963566203424580564648629465502080954804446521330104736631289151996831651062182671858121683854902222918917261618252754315029385526986285566666846414575358820767349188035878553979613276175251475485903046315819341222865147332193620686607382506518453220466399438212315529462774067849764853948778614899192404929709279532374888856879067128531449321581107949769801365189769119965318408309028535736904875206679462061961929265282736340616048970617944545968728936759287049443792346495024245613604517629432400252368068840396451373168952715385742490340463160610069180919572166530382968011111981736566465210335266480837995889848905904293035588666783033051815760112201131861016041365585321849753552346513439186254246514877237917057284349889147960001582247548665055538404917500)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15421794641440100952104542342568297671147297360584363853108679829933411870806544330691,3773548325494663492370518093766,307103908438293086831128519,126335341702677311637748777038473358094752484385313382974731687439137976675503575935332296,2562385147831254558394567804002575668181677589483130470452510292890505051863653221642485975366206206299493578380851392511]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 16235725416269690352170176939914359717802049268505193410579774030339440571034349467278331342771706456415636938621758619497236220930852735256375545396425231709485657480629782948329819680216885427834860603384450768613021376448490757246084982988632732908787224466878387580277557611604774984393651475362634623826396470514300826745114945955603885302392605515978640186398325440463006187459811991495468814686987071665979421144139381243712068934663219611505567220031201330108705954938882716033841221117543574510455397247539428058995155242700214662431821874493906641348187025847701929503248315336797826552104035087691032843194065294405369732110053260398376850072302790893314842544756240198320324690136212536288450874891142393998403231591858112061822769690266147343566989644205119207603508021976846380854611174813189954668098775207302641945336165107796253565008711409263850653941746291735309144660485524545459140957382156295701011044466863037689360161039858948057990212975253200660010401391239149478824559636015945932242572432366953364615660391038723717380755187997728798189410099738054555003715328593945874595637439664717643671156397398525621892091757539633463355445198970681003376590650168497211183879078438309971820946510794804862842008091398691607862358598318494270915810109030292822852468771417564652893673088766186566226442430463176338065349968691216155737488500509277589133830998222985114320248680846034598163890259824477189363888607373537752415760766305420921994542876818968217250164803491209192263343743268894696850611295981316456758647876970383244278558077157537028022597916887680998161251894646539206668438589703502362841748846360161522709298018905917475604258486897294025910655819057783921210769144127931929133149695886634405042865337485596140000180039559740404822884096856936558089893091970158039486592594722077163489774509878386053752801267531671573340823746895749500119782136195554112685031021322223621283630531281927048344952737668216048835747911483911678724426177711614031570345499365069104188916578572415067448063251634740107026306311243269557043930812105293122343609849283237486405020404840555949340691747452007798000343874619704128112790514676186932732847706356036169522117585655956436707147673064058527090805588422977078966659229377270716045914509650220418146245036043129730942145132043612139054826275897992624921729217285350236450379180378411636331603074908804283637224907205985030357942189241108642395561868718490652652462243978256850650807352750632249706752762522914739585623113712282316862908460779073122861139624331419956414299457594375835747250623751199350697567949632656768113366073843443673257950037699369025907970130031212443381378947527124023018589183028272444292537892702570843455345479672029939600052852819034227450050322105260)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [168830129751683872675860279554934321163,15421794641441647536421507763018292520415526776231561280974679749650563556183944310856,1882543291191418573254948893821156530850338557516886375785945799725864912781684809,168822179037181870983821840416345436234,307103908005771600743116877,307088558873506413172502606,307102727558389216710176848,307098003408192809157800018,307090625052979846950891603,32291319492581300602383184215650388,303084592106530002798009432010026922070,307102432374442046198853719,307102432014022134613880920,307102727558389216709980249,307102727810516029052235866,307102432374310104803520603,307103908005771600743116892,168830211802427063702622239489476964445,92814007607103154983282251256652946977576918167646,3054543353178562730402330879462850680860767,92815613549351459591379160254450576494909769363552,1393965407067295621164635955132559184572514,2744207168643302669891499069277429299425379,11419364609378130386232717661947843880584392804,1370957967805201417163056801065114061329167415106744421,168832159131683288365478114530485874790,168831104238376114281102819664729485416,2482868981214298688525495365244501090381929,307098594983131015152939114,307098003750571933954224235,307102727269976308206284908,303084592264995999232014138316289224813,168832159131631296880488400091336683630,168830779789156774627119493291257901167,168831104119526616954788625499365322864,13757044946469004767318260172465185621600560725304824574066,1882543291191418642368149415231844157767988479567167009588196366192592456708632691,168830374032016304810516399943858794612,334986064332224046161556641641713119349,11330134405994167054521717821976082939988291702,18198791155047296643706699561977253472787771511,11770332094436563569597013094338443455589802661117601165432,92814007574436046622888853860777711517919768522873,11329834912976459318829800040439526829935014010,1383073047606749477738111053539981549580411,2744207168643302649344630130307388179492988,2744205839009609158382258009213183010812029,1383073047606709845522670632539042406084734,2744207168643302669900058394615801715110015,1383073047606769246092817397343541594042496,61843071590249229137535914705290839511231995486426124874058751134485885057,2613538739745424575536073674415366086275202,2613537410111780607009648099431765003153539,168832159131607114232025461394845741188,1439800539547063358947929920841860729535808763798761605,168831509936045894333753121665005858950,1393965406418208970858621300495448833208455,200601493106978071275667529012770760756621025751176,11330134405994167371436792666684463084322861194,1075146929833946601983448098129224189128465221816716758090284314757207639702834574276958462094382024732811,30598917594036289467738694591570029055503262230180748063978429535154794507562071240844,22525135701626568128198005503684827968646688909,231612230434335907226975926372273201965000558445094981823423663432766849560718,229801322539978379774482408002021714362179291412474023347443679897589943513231,168831509421044701152261550511965614224,766340586537137404908493939511749226835295058166984851,11419364614695285748426423999239677371894640789,6228777328447256133439909844566467138893054864296153329814,18198791133111708388185531394110883617915547799,23762162888793997193370,5500247121648374716402531144789067987130155777571370030267033189101723,418008179072812449249281292936347877884576650879764082768803279020,69453588600580915814983855087829969997345850938033299225367105311450936110834810747046848425613177011,11329932913630597309738244644521422455767675062,28558593473437275072198810809675959,51428246223543669495021754971479140304744847274245906452230329,27180944515380376043554982240301244,2613537409462743491230313908604830719291582,1607417235671452225333989286804327090411918511132750015,2744207168643302669896369009772262787526849,8141376637754894221294950899823706112278451085212952998082,8632032651791602477149105775708649568611486640844546126026,8632008706547036989505555266311164543215827194553369145555,474062738296384684499966638728548905453761355109792983333534023748698069315801,1818554712956444250505354314526668362133722,1604455506439205557939919180973243920971926099988689115,4745496987221979813965681242186726397679892902001473804672753815630045,1383003253805517239581814414140576945516768,140913746226530035502874791130062500071,169110057451592297476820926928009849168697621516797224128745607627810290336428338882654444,225985959915697976704659801377532424429,4599945383641815552858700624956325804601646042693887470163272424091663506879004260068925252054870469907934142443452215545,168822179037181870983821840416344944890,11329720558159832705250926457935262601897619713,921992697589342364099179156150469128963705355066552578,170161792617112063254745702743688032516,170161792854883598031829892273407668486,3486156429862930598415211442439,1677080330746432310148372226285004650557705,20609394367216569377746364729274634,3451291179565633143910290768402125372783302716568918064719980919042315,6794577987854740846380247558351738524522274957897315589792746804359443,168823639380576856432417085208542851348,20852832858083464167720031226966293,6228807261827754734839891079170474895418790504820907618584,8478221264718499905441101186417663128329799034950179105985657218784279743369961501804860857757982,20609394355127607176186391064228127,168830860096694179899555597376829042976,4697654129345482414641315780716584428609106942208302731616236909598697403215032790105319954827595985327337765,20609394367218045963953400222003494,184783056765838292427995120096952660263,1600855086957507625270487396411640268304680,291121297052627109116717113934910173481,211367616681540250388610334545190793514,13649422757125099759717561666440951554551951659,291121297082375147793082034157992653100,6228813226941959361773954071451731696576205106125253751085,6228813226941959361773954071451731697904514814411626623278,91717390485000317086149685378193062459436011991343,6228813226941959361773954071620091543247326531797907517744,3424326285134969017781224803328177895391430183177623358852026526183729,104457127926718860556715134184287097571589019383193692916527410,202923301968178269913449430269607936454229092491996644643236086221026965252147476416966966,69453588600580915814843051907317393503713600884448815448681435957310329828979247312116595433677107672,1034939119228332498941054178446498015195254544796891836468504268531189533153472123393053667801,418005567724990618325554156823142217936803373922396690679006114269,168829156195997514676194844291573002721,788459602835187656067384347859940704485955959811997507766414580998511168626210211623995711443475114340863]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59462017686856612050593293349687660756726663991502203819071147077298642374269772469526370712190781572381231970769228152511955055181289818714043938475224417598763050359728597063109051416823264372079330260846809027540683597883785221517699515460983963935975625000556207728781741528593219070807886830944516770938261832708441336661593398053030582682335420801446393989140874473685151882430136596659796527369631993590333111899474182739357659040077445524774927481285900754616348847453422827091007927647690662082743891609970131493054681487561693153635712071925659006173061396067067672752038835361094967490583541676810347129387028387765535289576891202096958781244700729913993912038089705702497175712655498928989881660989840257420234331437954291509548968046170951936370458611993785607634070288465673040189143087010634872248493351101212683435080643126807006204406289517944910120883043965861799456080308222698703461768629544828264670716598186770760148728123332576469960617336004640834142367210485809631560971549459079281647292981248651990567823550865206980885519295422516577157340710967014328093048323881195495875841395208441132103892097108867114070607395980569830739779135971652299818426900858910661818722701333216583930911179178214777377508764320023997821377498056149672857311260732544697158517513495287988708574689135548703517729863617504453367710097290819048233223213003873743933473645709264179670566731266277582705237562372108537314550779284121546328553598746452566565637854493400329483760322001172394467951933422133106474491211840080750568076507524060080966903766470679234074009758735957730711068083292754662711462083712104782682352433577858254037992102170623616479263225523058985820909191643191371070246012576581182386410057706531852621562299650537924336781753122929669971175720207501404282717544634426702951976934806385056647758363771703335016838240916215518651141122844762712726254531441436675541763054114643039346520619444014125038961810465307252894675975104493349233871421487654443384103580418335709667529725215050523321576820885570073512915264346233166264074532129284051029713822132272597510687114968458814071464378068775442016600140491207037616111816149843100389494757236099368926331222251550751359735857318979202797577080243914842853944840939176978111713045852185077656182877805407821077063213177717182751830272696133407322602026985725773325945512330664734920727989382444326962617027381970506107136707269632953546140466905370075200764871626759127232472343916016448768429270032776716288759870127362625729480583047076904279191968260164139584793698906107491683242260458407823875926379654487583369850517118383234490428874887810506578061983976366274993105823723089598738417337358425402140562982280477614433892125724436031632474874170506260106034739697018476260311164442443425989425292386466587991661522089970191823118494935467815789632470119768541099502958103012665329627973031329320936141627334570086403769715077272761964937543515754562674512308739861116560975638106974184898792611583056612014968686578181671170487453634591697941731086768588908471024159734269942507925980646894385545701461761846652103699925878445814716594692969272751857973694396234799408890985148991754959285991658555381405792352681890848675139095003934628435760102247942702712084916554873901154914860214970078224578277737390558552357116423421521390511957690958701568400379755282749418768432)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1383049782140381446420238997487404221477390,579268630247190780585275447706977156233264274790689285819334931157,15421794641440100952104541338182914300725973463178333190636572248153443450841286685434,51026389088890408267651873293735910671888769626932266226201355,11770332094436563569597013419025356954341574497264444289995,15421794641440100952104541338182914300725973463178333190398853910097153209908854895572,15421794641440100952104541338182914300725973463178333190398878089204093521027257185274,15421794641440101504799906676003947443101854092000766222109192113548069970585699070971,15421794641440101073440760001593710728429612699686675443914881352898910272927935083516,418008179416190237319732159149531656871727644568051074254567683071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 46411608309519509108547328743164712747263808583492987508733552943165938955151504399956853185891344316306173530912524854322926402988645764819402603630794777802617606823004827158687352433407477541306984644658667961634171849905244366097548932125482511016749869551109631054040183290797333089267117958507047142548287204778471900605254880330120754525044150968200889742206715433210873445494878663615251752794839892140385332473870887537057438952894475851265146801161227911514886404864900416252631340587356114313820303635757957293016177756746859262411728470215124119208695903314074399446703513932543338288948380659954977833529979418072031158421409501877743275761654105997330924491387974732525751133407851170733400481580597866940786594763339681976796262248729049014631006172968507989151473064667818307835770369698766999783885434852514716119834095437239229387978295741031546839247530354035944957778273567587502826609351412881506266015566116403582594518740243618907503296818232540632744790473509636115744467086863340861508163190870316174111896976749320161721753222693366933542788903182351647430892973395175425337226632864056565599609654150400398467511704324919034483196358605637855643886474190512389127752842110587420189986940107323497075120183596158866729462802216796438112464162910194907350607840558275833721947784141314050822968705048893221179804397209128175009805872644745912596317364150740525721325829007511822435324865413038029131769728608139693667946264326593537199029463184573364788974071890585312383086825063930478436056021755901802387324377060673362818570239172489566721558538076642435983626369748628903514109226992052383754286971329765842924041536801080824432854903015310771980672014258674430279523610046521799369300216452675106745189963741216329926684001661512515617993512106958976060991444258133759065915818157246316407332453803214383227240246506671132588792689974414280091091880710112106221738353289840869547335226012506406901460240458827504625390240122635307099446495614764840715365834583064579220980093074214446350983990554076532390935682014385118925031362254188461674302463763517212220048763200294927304241739625771740195594638220948735945020814646698750812592693793280993800409149155684761179576230222209404584292001485874286246016931773099078287218957209229740929451737082614331344509723266457278265692940988026521445992091973790700369011647806289798486750846677042271625548048779597054875966899239768456489228995941709685999027488557828945180823140241311096859806698333254522556479340005883043480787797994697735698999154643359586517851355409967301659710604164597818352865165395355102539444071842842162420549256606675844933907223724314911346767860462322059142951661400916949515939026794859217667689557098781291888935775692680363690082358385665455883845942639062769510791535116071556386443913039715003854683532366577659934908675695967120116068124487466)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1882543291191418573254948893821156530850338557516886375781110096447406396082861076,568963797815958862356408515987676813647461360267503228342650668704749555992972676779263255827077316850720,8478221264719350141781084159177745940070062578362110851819527474957052083907377177376876344226854,1882543291191418573254948893821156530850327661169336015852884852117013909452469397,1382991288562985603832151999587407752180900,833271997587015470121593245788504832569723285046332827411695918459327458240983726238750851923059648115882,126335341702677306999640402642394433951546443368851065615067049289997464133646691640391035,28272977359460127963388155737401974838846796886316151689431903415858378113,1034939119228332498941054178446495202931068467001211034444634264495138949913546685783801443825,5084306861545787938611562166048178062469549874534727442443973254515783364217972844416891912762792943485669020936043804159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 16596543116806937746081342307799297379125107527230586876020535875974818769364507572764673267872668221177010096491881327969432138964148485295676018673736975374963338382280065335593359708252777412940872194575015269860749367847199114061534152162465927289096774882393981159686705180472192586719582142234717299947093386759771602125166096520990168941417449040542719364108894292566271206732733384875774622397038710312613571473684780265066926820390966363457035109139407496107436670783276296782668589736824885277027357134050921716441327743699792703264493933045909135116924347374420953338133615079280308032978298606040949529996713069181053471470491420570179136874683601684466908279001788059009309255001467158134812697448544236386584030124067902995755762206310653733684310889622096047866724460509416860309298761680507403218656874506932372372966289356028575780961983499546704195524215195589524685461308163564297121956810735259559660398881791050980208337329376416802457094881059504535243202264018382642859788458120843578051669353467307825567283868143389736289242281779697657614447307722151947699234621035958687360450367265107073696757344477189622057833772283587593473956640846080256622511773233091570508816263112607905266461542901031415832923697858629000543175351580162104953572019185207612928592391072756758620337940703545536624996211950734043695521483185061543300735448304992660763222938538940336763166398610837785762413707624126525312742142453281747587291448285803179260141448342363600824352677499972910104089305946451446976095183913411874590472673048019646596804264786215203032320018656414836353100188545287246908905449693733989771775982389315275594820917536506403052322605024000657368628336153928646930984219572430171729658485482436756410063093319727964458829094955490942022673211899640231621634259915146789144992615258811813274717187908400930976415558503713891787142726427464227743170654427593140787260582369983496424572392627241641399984039352093715132590313028615208567878104324074855202659387400916032391016078284364829981809496919617677398191829215507078523285131598384746848675984282041066855287670914633227237991551208065924538682889747047349031505225859525311530581760657791066093517134248243388511373097223721874978200104070877386889964786999245802012518349153340099919830008628678337335840445491829812509290139000905494135226243936006537176563523906350195710928975252654444013457138904173589017911125330213103400062333132342435116109843869522872304126173359651232812554872604756213113615859308731582885700717814572841857403164586925404105800928072051742037854049823841883644539184940430723157022245645988221530813100751443522757396672685860802475376674866085137355139529638371061901580270790624167071369326626422156471856439921397651783660114690709757110438107112988689894160629631736)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221264719350112138309314424809785065165013868237818518255871485998900630952140218918607369758,568963797815922195709502435883700799757928698661935697656245061383298132899109248863264074687251711375004,1882543291191418573254948893821156530850327661169335986108473395770659160073549697,1383073045253465034818224590138729085482972,1882543291191418573254948893821156530850327661169336223826811452060900092505339885,1882543291191418573254948893821156530850327661169335986132652502710970278475839479,15421794641440101356520200006675428572433271102496449966715225152874334655869450565629,829385725136111395859204361299989963150409043020449348851978254335]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8981296024811696371082761781474977542580164302323583616688679867304286334398079051778976320620655445152928392897463084020376299255080593697081772403154057594944967549299047913390521608094306743339804223409821748295850549981607038549459826281238232311840204028246714744831157097104649437908835401534131557028524599768458884726019309455575349346167365704369398802900458270899293823069148881684119752109541638396574405265431191525360538454276090445453264111891140245410219158374513484427308088508750762441447103993721112417389188831594671336985735718570661381044845243408567879748819741115941901532072431921459670295161598149441036365831272339370427889070342891267020611242660955175531900619041422770256514170094657464921740584621394824241142762438144633266818342599651274701147091023893113887785193507410272325196265327882878700942630684277018516703630474966497447985474410828640908838602735434076557183467051475509151219412471212567554147844206586003756314167201939791610121635119930558268089632975566051247958122265491918328887302362225160652916528385927676545096917694814729388550468459710048043625181709800221539863188312079263691934103011029917713548663100776798811674999061300017333039160694290961093338692051270721057419667477168406958394369194363156446699472431172050723193478308871362707015636425447400773061387056306580648224870214709052652879122353615491564820553257084298536851878038631177785570505572138019847173511177869305129254253679699676946423841901236488651655107940280368208091743782669812593783850499891743580313156858232255106559400191094342674650047843729162252491383502912607431919996485226249131013641169914650236574850995581658265651500808290804507373632201896022281440410923182806603842335159871750635802384314873272401781167259729986440517432471985442956572317033249311490415337604416113786320964644629376519911699582620884203678553797953545307854377014206914058779387620470023307173071416176304496320136314449378909627741121769423921052248398044313940423515666985383328103292603487108949060780130182190626867335048999767457484821340079950226497733738372425728413965571673100504207509070736358176724184574171774328857963262249076063054431829177539683356358525608725906395357822975989269140495638873763595609657829638865225069146624499957903954112460356448211740442680893712676587636948091622753827313045695092803145093622033293396748098645568569707635304746060340579523040116369868832942336104443540583709761619137638565206466697835878557129355429779731879215274342455848362845352337168924073097240836073142775972720908718228351414586580296990190757208720277802763582570305500558820007106351995504681706020236109304169894798330261813198740379946225367558940754116339929515043262164788319571867337023544484126183738248815855736505763696005804563604940785476)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11195970518188515269305384024649895243963021593,1034939119228436288457646119012745979558471529037248668129065208186746350783519649364661352827,1882543291191418573254948893821161646596718279146732756361433529242445812255013313,15219942570055712669593327224200664716581514535862338614010864660330704188168305144015535655205314,229802647850514969385267694905053200748075563856001366879227915277868336265667,2053459594315477521781184707901431387975642127583216858689435682334105484148032765451787418052,126335341702677310644234338640696590351533040601752806264579333615950784081506736988600773,250666332945173909293849074575368101112119424368698245935255733385006617435471958151117254,13617952293115030107805199925375164805810489849384806071840570458041751478607402846244973821671879,16821940996632391858416086490721538931622538727979234766415166092946054625745472196346217163241928,2053458599486864667649641443319987946603550648424040541213049501385172071372953969990066878921,250666454384213564670554796959650959507661721295740966473294848480381028477811128583436746,15421794641441647536421507763018292525531005519786890178206694815817935955143608613323,15421794641440101518322665137183538731388424226601857177381147021213740346476318538189,2057532671439533624441774042609740227075525896477166864979859103091956601316549282669132888526,13617952293115030107797058294100666011824155340996371639644571459210974463045683320852482539764175,1882543291191607375167694332776643677261694290231642856904007454249370999832295888,1882543291191418642368149415231844157767988479567167237373999297981021554846317009,15421794641441647536490626186333600213827472799951694750340069291639275044355054877139,1390248186638670919581528971858031530365416677260885857318542096169974869870923567222669438367152658104145544901469829143506823627786529510898132,229802647850514970791338483631669691847292394654518644086155534837812067154395,8478221264718499831326927068957965795030395442826875442534754188401217635716150195100491995789800,229802647850514962555535753640277896832315388326334926600759876724671213844976,2582562669242649678240155141854378809987779338069843791917690904759074921959281325152842132796601320475436609908011809279]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 99469447097863730289996259984019149531337922006179817867976178334135348202084212913097140309469008054025614069043866945905414474447069526818546570946466804868731142217546197297903798679550309286373663571372047459017276204307520055760811631249312044341509464559543964651652278780691525518597085334988886046085656495283434365114718701040940219756171929612226558835942341990317841394121227651790108208153274930282979527563818696189268127025521636092823801028914425430740120650269544630159914396681238148723563469149937100350827930543263759825183079664874548207473398081788205324075017568745329332559810869965770864937593952564760535702423819454070560490413110968697291116206197600432028775819468107063643374384405565921134753119309985609305558740007991578649744742058555223520204290548133229507858224927796034395953003694230657672844498587400497911624079308531124273585940004722775218394558640670982025469124534446403595981353011213424687108380647124364211639578638995645263383797079132629272783387455392280739781037881988218197348863652697273607622464501202296604522332994453692490568275390651440153243481002095953435321292713576966654692175537042767283905694273356756889796859263014283951325993426491436089288527205520177108799085045650564953942906226115593583904499388007445806274935972256356894312888497787002659053368910221905876884464609852861853507072551155774591196788880626457791830273211032070596374051747192688366502660776001784859838888763302992893742775139575060879314174789042345349072570012696210812851652782437214691623162223867450911231597099495769116081713434523690430892471954891585302851065283620686195964139370984369222068500107062172824935984212132611615247981675809638943584587617356447619953053313601261929806112937640281173364014586883824120555146659015408801933037342742911739972965231570787415256703751760095853619264221609171554477683536732779635849648289654668643895497818538743108903339657417128459890336712492933466894111048972312311063585449529649333536143214039529662013621503701731998260285873727729228166160673975831899298503598476871334250288732617130636469320863005381482902342169106852813768099945103563524965554585440035763158413768981414865463520024649450394300064113952602116496948638880930565024478584301698677356055334166642422725335977105166742753106052106881285926201011409480986030826165071747331293515567931576141586953257196236312736219310130193708344929276586407791934029143265363504563162350797175882768330928685111130797028836326290704693709441309063967354523458250297196635610803757439885356365885537272188277429988515215228240155537456443064937959466224884116786097839744592532789002485873213871231444523458532177714121992206564208784318157486712781680373656503584737368437632344612357433403556129391148388089301505924955213179472253352469094277598913867394756400860002966360788428135916187331392396746192567230468921203343517983306937796984315239896629016287256977216611214947345086531818586929710125524791480811752233295890386284161)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28052081036439814765080048051791735453163499551554556322173279916785777408]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 257 s21 14848 (Replay.Compact.unpack 257 14848 5711194118697039931600661523008217323352241432505559557731083410192315755664768550406995125686136448644379271769229040220042571034196545410006562744361294713764805313147536052238827479666510827378377409447996601736780351454738467651714350493944640543950711686648963616635409813886621253784314404181037553061175070956881192777565041791182538990961100267689731661162202673043415864072057895264413180794760084426907421022177943367344655064440648045390944664955639678245609475308094947874086014206002717754872750616024216190534177541287515133639930669136814225469770480561343475299917155735999868637343520821472751535242268576068078462869076274006790016739708657678576310450281823413760295956851270808433171647439720257563368070195783201313220098099394835863942830765499490633269170183558584665222735806951095350774294140550590197314137540166199332321099485509425976633605357930946954075866096383448256922253609847689385133096270956016161684036978366855221211753340460197532354916315516222753475123746587094278190189715021911995304688957667994365223989005328644480805044423728545540421869882089390074860822311694489639516503621294730584801074306249482472705616579994352608974827306490307337791005346162326110712697333032548706675544544999042776039159067043939781361822187182754668514437274584161305799076396688557262724660602857969337582105521134447711926363407417166585685004)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151010841286076843378148415399096142679971549269932515528702370982920200 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15104
  rw [show get s22 15104 = 33471151010841286076843378148415399096142679971549269932515528702370982920200 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151010841286076843378148415399096142679971549269932515528702370982920200)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151010841286076843378148415399096142679971549269932515528702370982920200 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151010841286076843378148415399096142679971549269932515528702370982920200 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=183 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b49,b56,b61,b63,b65,b76,b77,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b49 b56 b61 b63 b65 b76 b77 b86 b91 b113 b124 b125 b127

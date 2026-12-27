import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 44535522664463) (.fork (leaf 79716807745551) (leaf 79717881618449))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (leaf 84114854322197))) (.fork (.fork (leaf 84116465000473) (leaf 693273020434023940974270644232)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 29140078370853) (.fork (leaf 31339772715047) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 35737416605737) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 70926620696633))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 69823350956087) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35737953509409) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 47834058006599) (.fork (leaf 48934106505287) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 66527500640329) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4309323) (leaf 51132458688581)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 53332555735117) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 64327672045637) (.fork (leaf 117105840857173) (leaf 841863304062539150880236142612)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 67626072629275) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4358499) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393833)))) (.fork (.fork (leaf 66528306077785) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 70927023841403)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 70927023825015) (leaf 69827243728991)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 89619258433539) (leaf 107211444477955)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4571527) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (leaf 88520417992845)) (.fork (leaf 114909770817677) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 141302345244833) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 100617327796375) (leaf 135802505322663))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691307167) (leaf 105015911309487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 106115691389089)) (.fork (leaf 141300197728417) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166712108040133912984830020) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128106595147973) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131405532684431)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148876064014398190837610709072) (leaf 4489681))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 119311307530325)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4424149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 135804653068487) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890977997) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4587999))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 141304224751861) (leaf 4473333)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 1242968575345848894931856703606)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555255) (leaf 4588023)) (.fork (leaf 136905775554793) (leaf 141303956300009))) (.fork (.fork (leaf 136905775456473) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018534011) (leaf 138005018271867)) (.fork (leaf 141304224768245) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 117110135758901)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9664815120) (leaf 1138707))) (.fork (.fork (leaf 12214951990) (leaf 12886040640)) (.fork (leaf 13422911560) (.fork (leaf 14228217940) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 9663832080)))) (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 116557896908816)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 8 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1335315) (leaf 12080021523))) (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 1597459) (.fork (leaf 13422362643) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 16107044883)))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 0 16 1 (by decide)),(jointC h 8 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩,⟨(jointC h 8 0 32 1 (by decide)),⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩,⟨(jointC h 8 0 42 0 (by decide)),⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 59 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14228414548)) (.fork (leaf 14362632278) (leaf 15033720928))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 14228676692)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (leaf 16913031292))) (.fork (.fork (leaf 116561655005256) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 123159530176596) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 47 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2629771) (.fork (leaf 2728075) (leaf 2891915))))) (.fork (.fork (.fork (leaf 3088523) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2236435) (leaf 2301971)))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744339) (leaf 2793491)) (.fork (leaf 2809875) (leaf 2891795))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3121171) (.fork (leaf 3285011) (leaf 3350547))))) (.fork (.fork (.fork (leaf 3481619) (leaf 3481747)) (.fork (leaf 3514387) (.fork (leaf 3530771) (leaf 3579923)))) (.fork (.fork (leaf 3596307) (leaf 3678227)) (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3792915)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 38 0 (by decide)),(endpointC h 8 0 41 0 (by decide))⟩,⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩,⟨(endpointC h 8 0 61 0 (by decide)),⟨(endpointC h 8 0 7 1 (by decide)),(endpointC h 8 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 19 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 0 21 1 (by decide)),⟨(endpointC h 8 0 22 1 (by decide)),(endpointC h 8 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 26 1 (by decide)),(endpointC h 8 0 31 1 (by decide))⟩,⟨(endpointC h 8 0 35 1 (by decide)),⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3842067) (leaf 3858451)) (.fork (leaf 3940371) (leaf 4071443))) (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3088547) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3842211)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 41 1 (by decide)),(endpointC h 8 0 42 1 (by decide))⟩,⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4169891))) (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 22482960438)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28522758198) (.fork (leaf 28791193654) (leaf 29328064566))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 31475548214)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 23691001920) (leaf 24764743744)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 21 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 41 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 28522840128))) (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2629699) (.fork (leaf 2891843) (leaf 3088579)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 25570115656) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 33891614792) (leaf 21543632974)) (.fork (leaf 25301729358) (.fork (leaf 25704382542) (leaf 26912342094)))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 21543682132) (.fork (leaf 22483206228) (leaf 23691165780)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30670487636))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 24764923990))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 20738474080)))) (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 27449360480) (leaf 28523102304)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 47 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328408672) (leaf 30670585952)) (.fork (leaf 32281198688) (leaf 33891811424))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 29328539760) (.fork (leaf 30670717040) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 21543977080) (leaf 23691460728)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 47 0 47 1 (by decide)),(endpointC h 47 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28523298936))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 41233498071043) (leaf 42334217707533)) (.fork (leaf 44535522664463) (.fork (leaf 79716807745551) (leaf 79717881618449))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (leaf 84114854322197))) (.fork (.fork (leaf 84116465000473) (leaf 693273020434023940974270644232)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 29140078370853) (.fork (leaf 31339772715047) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 35737416605737) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 65425170161715) (leaf 767577834835439090877182820374)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 70926620696633))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 69823350956087) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35737953509409) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430859288579) (leaf 46734412161093)) (.fork (leaf 47834058006599) (.fork (leaf 48934106505287) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 66527500640329) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4309323) (leaf 51132458688581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 53332555735117) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 52232104534087) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 64327672045637) (.fork (leaf 117105840857173) (leaf 841863304062539150880236142612))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 65427317907527) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 67626072629275) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 69825498701903) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4358499) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393833)))) (.fork (.fork (leaf 66528306077785) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 70927023841403)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 70927023825015) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 89619258433539) (leaf 107211444477955)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4571527) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 88520954880137)))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 114912857825423) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (leaf 88520417992845)) (.fork (leaf 114909770817677) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307055253) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4522391) (.fork (leaf 88520954929301) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))) (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 88521357598865)) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 141302345244833) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4440493) (leaf 96218744414351)) (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 100617327796375) (leaf 135802505322663))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691307167) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 106115691389089)) (.fork (leaf 141300197728417) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 1119166712108040133912984830020) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 128106595147973) (.fork (leaf 119310502109321) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 131405532684431)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177)))) (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1148876064014398190837610709072) (leaf 4489681))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 119311307530325)))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 135804653068487) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 123710025179351))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890977997) (leaf 139103053766861)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4587999))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 129208120270947))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 129207851638955) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 141304224751861) (leaf 4473333)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 1242968575345848894931856703606)))))) (.fork (.fork (.fork (.fork (leaf 4555255) (leaf 4588023)) (.fork (leaf 136905775554793) (leaf 141303956300009))) (.fork (.fork (leaf 136905775456473) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 138005018534011) (leaf 138005018271867)) (.fork (leaf 141304224768245) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1286173))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 117110135758901)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 9664815120) (leaf 1138707))) (.fork (.fork (leaf 12214951990) (leaf 12886040640)) (.fork (leaf 13422911560) (.fork (leaf 14228217940) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 9663832080)))) (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1335315) (leaf 12080021523))) (.fork (.fork (leaf 12214255635) (leaf 12885426195)) (.fork (leaf 1597459) (.fork (leaf 13422362643) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 16107044883)))) (.fork (.fork (leaf 16643981331) (leaf 16912449555)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 12886237248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14228414548)) (.fork (leaf 14362632278) (leaf 15033720928))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13423370312) (leaf 14228676692)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (leaf 16913031292))) (.fork (.fork (leaf 116561655005256) (leaf 138551887888456)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (.fork (leaf 123159530176596) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))))) (.fork (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2629771) (.fork (leaf 2728075) (leaf 2891915))))) (.fork (.fork (.fork (leaf 3088523) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481739) (leaf 3530891)))) (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3793035) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28522446864) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2236435) (leaf 2301971)))) (.fork (.fork (leaf 2531347) (leaf 2547731)) (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955)))))) (.fork (.fork (.fork (.fork (leaf 2744339) (leaf 2793491)) (.fork (leaf 2809875) (leaf 2891795))) (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3121171) (.fork (leaf 3285011) (leaf 3350547))))) (.fork (.fork (.fork (leaf 3481619) (leaf 3481747)) (.fork (leaf 3514387) (.fork (leaf 3530771) (leaf 3579923)))) (.fork (.fork (leaf 3596307) (leaf 3678227)) (.fork (leaf 3743763) (.fork (leaf 3776531) (leaf 3792915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3842067) (leaf 3858451)) (.fork (leaf 3940371) (leaf 4071443))) (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3088547) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481635) (leaf 3481763)))) (.fork (.fork (leaf 3514531) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3743907) (leaf 3842211)))))) (.fork (.fork (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (leaf 4169891))) (.fork (.fork (leaf 21543419956) (leaf 22348726324)) (.fork (leaf 23690903604) (.fork (leaf 25301516340) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 21543436342) (.fork (leaf 22348742710) (leaf 22482960438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (leaf 25569968182))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28522758198) (.fork (leaf 28791193654) (leaf 29328064566))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 31475548214)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34159902774) (leaf 20738211904)) (.fork (leaf 22483042368) (.fork (leaf 23691001920) (leaf 24764743744)))))) (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 28522840128))) (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2629699) (.fork (leaf 2891843) (leaf 3088579)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3743939)) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 4169923) (.fork (leaf 25570115656) (leaf 28522905672))))) (.fork (.fork (.fork (leaf 33891614792) (leaf 21543632974)) (.fork (leaf 25301729358) (.fork (leaf 25704382542) (leaf 26912342094)))) (.fork (.fork (leaf 28522954830) (leaf 33354793038)) (.fork (leaf 21543682132) (.fork (leaf 22483206228) (leaf 23691165780)))))) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30670487636))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 21543698518) (.fork (leaf 23691182166) (leaf 24764923990))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 20738474080)))) (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 27449360480) (leaf 28523102304))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29328408672) (leaf 30670585952)) (.fork (leaf 32281198688) (leaf 33891811424))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 29328539760) (.fork (leaf 30670717040) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 21543977080) (leaf 23691460728)))))) (.fork (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28523298936))) (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144))))) (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,513829190448619188720340998,62721974620447916003343,29856974738307892275596510602104849,29856945013238511299420266272559122,36348583872420101510567642270797845,249914984625695158228834904699001540631,36348583872420101510567642270568473,305741587804228498985678562294759821338,252573765106094788093570478387890655261,252573765106100831984798803976665862177,3763488851832612090560235606055,4536095224758256227553485590569,36348583891762914624401709066096684,25151990491887668129870123727786031,329669314529127012267222960764056244272,252573765135816229811517976824885186610,334986226631124635566015799560618381363,36754123136655471211105567013670969,38944762046103104174287087970193468,40891873363221060489675871935041598,204715716399240931661029344854877540417,36348583872420101366445856051204162,4753999269073820604872522731587,244597423595527730984550854077231665220,3169205089899514502266808700997,281811994949073091083036218040371122246,281811264752620426047860531181550571591,34400878286054996355003299541553225,334986226631124635566015735788138664010,281811994949082763079942993026049380427,140940972109,101211738190,145237708879,3644650234838908657026756776016,2439314167801031911181859215795346656301139,297766625527204496884829708158133866580,281815159004971260743622292214492958806,3644650234838908665822849798231,337644682622688424010962916457897136216,252573765135816230549585931148931764314,337644682622678749505226878858565652572,271179793743935201530920368754601496669,24989711405599679413259709092335711,29856974738307892383682901658996834,149531234404,129667010661,28558900526093217473228474466439270,146314006631,149533528168,136650199146,212692057483959033993285391561339703405,29856826167367962444069992996016238,212692057414605377573633345066795798639,310722272073888647323062387,310729355623630548272943222,32027168942542960988281,129667797116,146311647357,146312695934,334985983202574757716887362800646361215,281811264772427466971574516361242873984,281811264772426257750606996552715341953,334986226591504509679515277860334735490,142013272195,27304225998921011302534,3644632100508856551023087980679,1287211731688800043706501192404475069912759643485245577,329669314647975301553575518833496035466,3288099321908733349556975440011,1484759985806680735895459857299617038740705919328587917,3723878398533872701730916634768,30506011848043778176203174583111826,3268289863133344097525284802707,304677643984648196863725718,127620898252338543690742159934210707608,28337441763843861024922,28558900489821458316007685877665948,34388352219162156208286,249914984615784383621548223609961156768,249914984615784381850534671952799076514,212692057929625910616795628322530791588,233962301564951795799709967101868380326,233962301564954213651349200758264303783,281815159004974887521045144715237003432,3169281252668872079474821173417,220668398984603230484223859161219600555,25962752021863400093065534578921646,212692057335377215059369014069516308656,265862476112590165051119559366939250866,265862232723678546680097515606527971507,265862232723678548598829126245079847092,281815159004983351034998308820271501493,34401264525765547754731697400451256,265862476172014914599720371987679809721,297767842154862020708459745344818778298,43162096766047774152942870219264187,24989711368122979023220606944547005,2308641084901010426155525582032168899842238,244597423605431251298635693903765213375,180786690857339584946068513693184037056,253903155380969617994779996593158066370,144701558979,1426203646406453473859202191557,40242836255903469238386607994998983,24989711405599679323150328854581448,93547390229519960823980716037348293656354012369106,206045106198743161470135459087714554067,1687966048854480099623108216665793750470870,1897366487754721052171738174488516070193837714795101584381653011155063424845713687,204715716399240931660975290657521897752,93547390322087401046699689491932422394316163485984,162180745052741368800293712649786069284,24989711337899243128920736365383973,766340220760227519070050025802138394500432847611990314,2308629782568754283408842667279402754740524,165507790354822323599712765840233894195,119644556286174483091781704285918695736,84775704011189137230735408142052303391589549740356,271180037251692689122488069898568995141,271179793743935201531046476141237637446,30830530399284353119650688324735303,2376999633872701353405465596233,19472826683277828616282529069633867,41216362200273177273388948142854478,160188282371870277562698184709366190418,233346445348441851943293271,16876995224699094920691357011415385,128285187771310770960080228875850322271,4199373111202938668743448072562,422933443246685021451549361629967308145651076418204291154323804563,34401432955729768821830085427597726,14280401093490748104616188286964162,2601945890705261497392593229258309099121069440657139379103807249158635,231611678267589224859334367561153869608979161320844791546531999583640702521855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19240247841567367139873346238158192339149463654112031861586067339181467166035834211838467469165076198315375416639017245832943305004075391627257379331916061004185045297437457508905122373645332696737620187953161497629398193055932683301510023130964008356731357289392239783237861131647974641141845588788007989381952832977732270975127411225927858929080123093539487746839286689925613938246667971075379174447566202457858140294676132992991569980515372726939626075253435618363416486581563709794986388270541725121198729437434601353597194419284651199051614911787369009260824240905389368324303668092484012055091425142324387987266460031282645734922323272429375483431677030635914690160612698457957892371112986133263270341191859858650659046039765559502396131534798952100429790074426048930610916552984511691688161440014942314780512808893314305669886413539935899826301161492141704580552771776494414716324327877266562215198187074058350824148082615999408539357772790078185425878089263722826842628870397450216540743405798509566870289601172994247798111960573484236115892362342979095180967457721828562386292306888946136375695817127604514279887854405991372382034348256501841010278681110152993754443336244863208454290958650889823127913697553042200080252911860771546964594337514351673805872746796841859508593044974280398215486896326920628984887379667426744810524078832504372813111194486080317491937709298917934348311195442773897587944221947801819570174010277394494362310218677107731002563373788645864069019592905838155425729677597489024210377471574375425349807949338268561395756024279018709464809814256933304905000443130645836637134177259161321157478409113901738522312507295903544800913565095524116388231560959353241895115529008497050158906993566264602011419226137411626031488655314634490817127772690595452936877115186941870922739920321868705610736943432344504655845927062808369212853825005780236718549577101329076540627288195039120412478954014186566597466470382537956368113218301759605858537241700538136340262400849672024273754270408109315328239462084330704974982532829398592719642322495521873643360882803632701991123815448915224543550987199195015033642220359696325348895459610021500278240023902698134758823203073506608057518900635139463644596683123705431895526698966380828229728733451099712855558427424023561940685922552054170831261083859935084404071971311887228272461983567188879517215001211431193763806731119416273608631424523389866782714071206569504743046539974714597338896345701729791189548389334475968899704742799115882506157099957511686399489013960693644582084554614188296553764275027171222352697630539374140304421913948573165717658275229829971274765433797594455998542450022051031466413345413340279061573861128207558753558618081916907215850540951387655021713507873534610196727834208690361781572233024523222412336177051339848641976230702013254509003095500388146827483263045890209695140767148176202340642122092759421440197855301609183928894089992652597053701499710638032512373248065755972493732670486536558230525137276871981968745588864147522111576004400559201107172509155755030178761215122817945508559477638531745720979771470378980266037673693033794459348796215834894046970287845681766333237103143033045665912691643643998972522795042518599473214331753588027461473658308764131493805533275001353707851050089745700584004427255406403050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [394959865772200573126624221910855341438798868657334775227518915106,1782706200384914396352170005062,3235504635776338962391851032178456198489619872441567905610395621102173,125626082544523315619432154192151155297,168162676701777442693945884162443022957,757337368042525310721422728443944668402170550976877176,24942754491898551341689,1673879918983902409508805775994,46605911636671548409117179314523193180595308096164883918852741,416350621205066139366337524919765927019913012756243653564565656248,20528096407643870416335508832096955,32778473683437399161717882312299196,32940752769725387914361492013159101,33265310942300775141890164678824638,31317961906845500442008207579779775,37808808416700183469757949964554944,37808808416699888321852770611729089,92451085595566176916323892144668652374507449848515,1782712243390789063004150403781,14766852084827947504147050811986634,3723878398533908730527130325709,129669632719,37889938074459964754846613085688528,1225163409777651355497470777062224149713625,154873317866511833282483166205365031650,137589296963963814097795986336873288427,694478182710147945707369555582629367705976818167288566,10348770932213111318946601275159051589010952962,1916619181397263761677444477648916854706948,154205377107742436868488690105951294213,2545508197900856370166179140374,25151990491887668129863527463326488,265862476172014914599720371986606068517,25151990491887668039765141536477990,14605048363886200681223671378973502,1860246973571414331785900520279055184718926062501985547808025706657523690180285331,4732897035092741718812187141780816987881810514645562790829,329669314647984973402962380026981684143,538831911999275342678734236523650919666378876485997492,65775379882724041503454045902633739686222963512252,65775379882724040854327771836576698333798621877211,20527531844118269780211535685719010,6204080781337117373977267419060916077982253197092091696124,16414655278691080016291279317609203008501552127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 217738489046561102896742095462578039807325268815155027890924519809112212987206177112417957948463500726811071830158800192366489047215541394131615107980413078472487288038773789494968766823186177727562490955495951036312709342700361658778489857223803116570346606053556385790242457123486651460256902608326591994109797570513481689809354906275087053986936893192231139588093372145863302288022343660299828860276626180725364439214413043970099615552620898044486026606617504792893561969413247347910969497030147230448846708870284492502921169773121897562597556706360933793568958677531737999588660110768760181154413937389018183306296154867373429808388748824811695982578969765404530392748433727599589791133167406623575870944945004722868167978686357909511975431088479367319032780089374755296984820460076337491226392657608356144384628105898355151561951041363561282089424142998182048164003310234013637304084955259390451374876413144737080126077916355681936263517679256252244649927568131156011469755127477096725512786206636092306694616504819139582859486843495952768590994213947546030918004614163230917569625401067345739499671993893016520010688694118437828806197581469166128487408378591307576390886438419948495295248759493436592151262507496910406780235739705607385853067488623725370647370038012339758723413240203988845333928568526933598942802824455890961978763827560171986782217413562912710410360128982135514723641510326865373609465846875674288645171297153464599156061236850820893277815247598166452499040210525502804236983197236267089014959250225574534266450909492477529660123187513085326361384212844483889644640479204978104893479078180816817831917380935769926873375092335035415548171497296788239888465808245294399963632058742244179211434294819623906861619828733466949849875421703858744930998249314733483959239090018496099436521818817578253611558482706921953789794210040391589594993223611652154963850365403170436209288424388994658130330769282062702427921423013993375302258601344442176642507089469864426691929384212516047179750017335437987475917503208523831625395744015252512455319945093943627486904866525050806696401074681176081455974154153700812107425281483312960715926606164219111738754678411804491804222853159199068767244675612298313763034993806761329291592492584008222744899391562213391413946004371747731753254422604146545605221110580117367471196067524019334086361543477761543704755692634131718980486449466031977706691506755130263411244381513817090417871913954509535274875742051623804925195117023230358824214146087927907190903855115216890789792011633290067417853318713109920328198499075551346902906554158405451127070086669326712835189757957000492484863139598222270801733582594809072948565144626123093861326348839315433678736118936909829284675136093324531009604155155033087478560565230565769630414491163316022599523093259439605989562030340532408981321676597440012904118197214974145382596609975472809969904)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [416363075097514777583165939459885263789597418514317099069077558360,122303256102468870087903615065306797146,36964013648908528255370314617720422923233725459816211948868709,16877015066798867961951534610650216,337644439194159098196006006725696951408,16633309200216116923939031114945650,128285431239459015359662052280944399475,329669314529127012267078777397937968250,36749247230205791671419,413071664248361300751287115604247477429504585234640493403741197576,751372981109441415736553357231815126797862901886588249,165508926308408199436049346892853777759,17363000510473306802512033401116002,11419337388782131451645641081158530372546434409,17363000485084535830556362831664516,3383883083967795669069023035071533336092910633781188118397848591111634,3451268131452930032432754107927731907311000694782449446940577521309145,343906438642474215783813702809117557950848272463447762151093566557667820592473719434009766411629432254468055267253544874217149951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11153612316430139217161810095923033894471284796578338547789617810045708198004196381612727751895578630198960614642508632383847495574840832579469932953014392967064919845127994335074993568421914638604976473627886542994302657784080188741273061120822696643274271913280324384812051415292870047939943968023380182764269689804750228954904941522404422178596934945293617051527298327928873162655675216252843101566100743738210692589828700971242286796726495507614569845818684281518854279325353398811065099847805781242488777115659515417464783978451469176373840343543034544734523579057635758429412763650924251171668397235826178555185375647913839275031081187906118367332972633610017463580348946433488386162644112051981021192960305943630232546740779899161487663325759893183697736222317284728924742462607050019431676952414351867402116719023168925182748820843073174998393577390369660358915792719088587717882718337531530837640497167691694499646373059310325855016321805420013098056073441352046115383850414455753333231924048824579402292874972543545641883297141948175782826113482576927338968244032188482506470411004948733242687522457818399469710753963131294000775205860837041031533663131233932914923610725403117190690422081212128966761524928607738671331215169874747903893008492399053298253963261533499620753881996607846971948720362238671509165652453444835756257278811336171113327144823426968084605709032945270279967696356625780373164858325656241537873001672801559838389559557620739650964169723949166961754300916390168748297626327835939688614292411570014155753959068788209537338765193455303336528564212648717664937678451995168666206123821167551608877975424902524534515200164193339347763809839033473316761350407219905769546447834051609929861107140431180176270380046940031915564824305400222581625721697592132063813795018286391832572800295731491661993490391728228935635275548266091017049365427928347768486267865369712365007010176271872328191768283273049431939110837090161169869194642748546194349250341238708811307580789432863116465181839965407796196803980287794995295426643857813486085282382054025027973401970852353506506500061354051891249356861270545320324749546336044305390871991743248061058710644004944818358119121595848479511751418589707178477463548123881446654566698639613729888132650726436644137852249893981652890639809745388087247942672731713458721667107200534144469166220558101515796133638149004432362619968270374496463998742313772775613915341542985857706495221130057664053757153078388538920526405274364345000172385167236825941181325518196691881880927686541640976291203827741509542544574708676529385574152953664797774244198770913492949036772494489949839477840787001904183302757558337172547073474411041041153498575730706573776615549819973886136413973628006488319604097643829185909242024163572338026899728227732239263215415010001644)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [319035490681676628510171989515533555220,165508926308408199435779130915211548183,297767842154862020708585894520412968473,165508926308408199435995303697325331996,17200721424185612963590821013198370,30107680650190725420582,1802583359596551916773294839356,50423787124726033900035900490703943429850750708858395381831370,212690516010896621932307325074059302616,37189807122654071199449,25962722349988821341376621411571434,114991934178446731835314865152853120786,413071664125755669709094096819846704904153520178308380739718190904,170161386562903466761131808088163718983,20203706546543952426349813718685515,311059148824479106846075963685976282959,5934523216631897545218722287661325828012691576040091916113,138792769362,413071665547917519405560867492125756453006666019639025881437017940,244597423605431250413191978365706737494,265862395022569459364472591800288679767,6204107719735296657179854451226295399262033835732717115226,265862475835286759219624245176182511452,26861702106004626970471,265862232723678548598829143839681812347,26123706470954896463759,227088549781726938679325387942591469474639057250576022273060339754045985101713,1875132592620699933538088436439998848014887663688628326482424307580307294816147358,32454242362093741088905258800256960,27304225998921009829829,1860269589103388587024770493024207296430713242725849816443224379753546703637157850,41182078889528681993703200012206210694403959957313315356022764,409779652072624185430537847962824187135465439386653337649651226623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 587177846154677565969575722470120017400117528431059153564156482315463146411671785146403846047780428647618863208109703532444882095820172412565658291764662977750372464619335447021922523280161485251476531107989193586494562950005938735118772509671060896896050458962229909901784061631118181009464614900821746688604926178173690098067218185827078149694285832693994254275710019795246714681197234848702549780277053149383973261292189920116907112495076451843058905568688317689280680981192039384471868674765491315717332480918829552134312010418830087919170957275185487558735507880141473828710624267828165153526440714210150067773586567229078342300816922149512708771599631461319776595008382874430158372194593847921960599303837530313297635818303417643429432602158842828911560041590403093148342093429711802073556433924563179872199583018967128558066427898798160942145721339155812483811543060189723663627357279289134302739928483003680077761090425482392736479733779600348759666210872347958334119353974764503961412352141587567004892344447283967962222387341879850242662064975265731963257236649144273317206832608810178175769017016816055538472622404077893294861161643973097472087062477977591515455483120987602515255332895397010805822984075072755507282857773308263849030694579275332973872004100030753032515023146752222740934871617005423203092302146473562966538241926976252417523096643108270205373822063359301701171423310354336628017317607487297785732345144456577525064283456758851637437419755088403024805420873906259801711629431011087863251880211512718999585867161333963690264079234619540768731645877901916440517450113528828470883196201870986025577786206742450046191469014598388719544250877614125032445844560341701035962080217126970087976771200275272086100684115221413704982019759139962243020018981026554236239494725031575835813862981343201594836174356281874242960067348481717075599370557734199034074759590369255526226424886623954617169652255332933738613924774473597777387697834587555957686724158060753192933580113441830675816491207776641435221068524268344245768088711914957616250386997147496807719408230505897689652933054015659379109248930758217157934159424559669390796658316046664113998704144069590674916651238711796158211984597248084670671135343647701657858158043603464478928498986042139323007280710923635547406597802735115387353843799769638657653227857717582296115874361553496923382956274347227044140941419646720145744065881307181804467915110811221004785236363392628406542398031022973032550069883993940081179404519556742875907218039142061761394172828570929877258567882007715117456231195276505337052808647687816762013598404890851550384313673101410565999694224832760802939243573306301994110402436311498587151367029434052037403340897665079250397194518896315140552064215132095824953976823828854953832929275321609673731975580901897581608961181059480277678951492926239844396435390745118728724744734417758394382842071750880644581820160)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26947653268839231963635284756452217814893143392633231031144318336800233578,14605048363887233698891799113865357,3302944000379379199407370247761072321245242871433814960657920874879134,370278904007138758671411744304781917538566901132452389642165557448,29856974723800339790418594275793102,38944454997077333360948870497736913,16876995221071727490333667347667156,11463938866546901962296727345248313095223875804,29856974723800044570451421764786398,526858559656948835346788618720231463790635084788373748,1802583360039219731346795632915,980128205339789712735389905185137081030942,25962752089563983969351706162403617,1312278362197861317354473556595408277444912,17363000514100084261355920925235508,41216362196644038415075866221910325,289791500535351403257753963260164872503,225985959727527463070199269778606627130,19472380995848433136927741145880892,162847711889326439360119531363166165313,15239491536335597270935383899479080447849493213317597332775631246597776683334621043010,523865404303695136199799350362837606342397384684837191,88431287059663199561875595973254363853903456999753,1022704964941096655613973803901782910606311821494969448906158454412604559687652850332485130702,2359280039614415691849767388840302667454780593195913252848299461941730,523865404303602584049593102774236813382063036794771952,114991934178514433009378857693724383731,36963866523348832208102559271640923163432870840772913688320511]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27986899600018904475104925317110741928981678245825548986231676545233397986274555359500224814888454235977982646409455492475446299445418287831289782013666336588267449825197692501299930647428032176152504610490363710738973455099929754985331474082461600493132706513788355614709204365556537600810434711899983874793854025806705053595053146241861936320161968983076821096730770751208149850696334443699070590408002410533151865100477766705190908910165326200154396322420236946181800495565014537083568540911224101551981627212627509452036675796353529758499533334362730339598261468888028039704939262543656445188731853930842739813136735832468564542397039383994186068900759964930896452547992931850527035182328713036383844012425445180313912616327483392434394193651855545261855287719398111292363286268026513429507538477309401433039754028968333525294526521413853280753413831753426776393922634742654136583445161963061429223798954069511137233569497013124746445829569627809672567149030999120624968106110649709083797378057611964443630764045068330979139129688065705374392012034911978620672859895248731419438803517504282748163525450449282065882533073221193786601098349250741508194266292749881044398990326071088829119264940271675197696226098251859674447951614320544765541124253261190344863572501883489845300406102805105842823320273545478894359410236108314557177744641076719108918297370445521771705582426485511418083832690201703476530666800701457669344103172869873906287907853542680200372666870986158801281364308520625449282012996679055507960773552307075410921592383519096771179952503667887199296781268494287327721723866325034560199187069143621464436670263093922746845587798799412388439291037674435448881522466376966893370824895605457876156582870077119739525634306610651929927315948487814725337486034015891228117083165755182559440371785638180244653433909871545718539840417765419599511181794678672991388551426561376420882109529749281354355622925739988827511424827656451017366927590755867509616298169986178990292680917327460628849440404090110108355800844867557253617005462766723564283626599443641726301702934062164119468683419715937524244843918406591349250994167545297444990015242602756578027220463656959316156529749458296477091458504292115770063419978809771060131592054497978410393140342288435435472201974875961497445715431461497151858676809114567448982877441980509344787493335587801551269366867419212180075387299070564328526020526957846792351884339217534738178624615808981380750988987194468178533002747495625968988582845660501277349491756516326161723248926152259373457508434871353262460961856405415231352121579098184904967742019924015119184785723635999822083459776193359391176903979258197222058774494234445856691673094217546501479963291649235854337717174641693511928496999761668818707886976514542245114103461511322628054994943285051827580560020736756)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4912455596463784758257670167052,3410846311198841057961295376055380081370030257840650998043108591114766,3464769509804273487464794709569372457745163187217112960855530696448555,87697904442681603101243548633065390791840364075569,15239491536335707725843464046070287184199066946617573325131389933943156470956913957443,15239491513719954841772064480812872438340136227067998994056678732617433908341907757649,25962682735907564155164629111151187,37321971159045143031472553543998037,17200444091763938610147833189341863,4437082994599965164110731025107,14605048363895055118379051963751128,36348465030176330186136438178847450,14766852084827504512073304140520156,2119506898693857807917482351326,227086119490811309905549474040578230934010544182313041889365494032330446183313,125626082148349853638616954116767849422,16795826000000407525639988059413475,718426348539452120927895286685623545270634283024882686,305741587853746100557093773290724793343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1125291256676160649537190283625182842169407908882736392948509615940600544367790166598033525699065046729892492371958879117319204682139376609366579884775073328005072359649839131965944343661699138877473810086112023482406149029043842859842375908263683440086175881706401617222534545350436314343083183360637608433791787531257536080740858580162537024921032437746907877464719642955872297422509883562775423234221104269208879538366830629674079346523233277728323146373252748853240843434162328436535348524734454955737668037374687366176590560977417069331773688573348482679832168580406601012841542042619401375959904244287600986089004884365939470334013436509491526510678486718649755479675633446483222368053633278110182272815002122235687130100726787619563010993309954751965092577921705653050720331208676409675737392622444074133301889867294139314371502106842498735429238242314260729589469967886633751818503267305972892909445023329349960857039892846297016494184955248747893853320726725758561436429881289117178734052165874258212715333946045265426722821764396349243403793575450854208427877812012169133208878151225657191303904629529122538298796853094047317487520551902344392590845234941934072533030235906755313542948212114890660237284277717594325425975227945709418562885098285230191566556002485438926178913201450941632937521396297689035544458086592990849613688746497626343156410062599329483661537066181850434024389099193225561968317732152229139019911998220872858479504626448082964406797536720413720885478256214180688792766689414160171076581710407717368849409320677307119559480992686932334127588799645386696206853005450935025502121665161531269479014567067379867486430995130446038216117570481617763612953831719053832858414454332085920762471954188874959681363468177879865262766225490597842707119650368170807790906542782981270975893683814948000820168385133204101065858438913077164568065107790000359661723433642709208063200866518002373562802658626016744286708904589366965316210727091072578989668103705062280776294764451791508822332114280363168298295101696924041096544830682020554458159845541665698698089988607922806126933878093443156673745799383502237378666126298501972676376228166456341352477944833216051240062984858946143758096471684341847044045036172186913823726508529566558739983947451817133173488359194065487248576463773389220157850620120688363605017766079427259587247896475499220660555717490457858514838164660015922800019897891959304395835837841022160095859114759526039306565478578730840836416723001884022917680921055243446913440721484532850279734500853570023128671281431354027221256236652845346609783592928621401755053862635583155827710575597041362228227541236367458086317407473117506181712362174305794679231073273843594480847221612092494244426958034978070364761786240872740829850755492309638341804321806961622439383506641667440963242043128559286517259678)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [27720648895878464961828121855112592839079277202144475168723514111996042629,11107034338711237325183634551321597627848564122,124843250561832561087790140796231022635600070678873286527902136726033940140370524272434644,1860309400585778967854233694020375946337796185895170212987192831617261144161492445,421297380529373431731348732318263531362363984205891598900777295334,38483127579151371848638244922542729366016682561193516707799025447823675207458823069397837495390819969499247255039]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 499840926810841128170940851573475549201802565661129157905629525601808603637939886652624170212662507434444200183585301211096286964754027216724085662366215358846064496704170818232972583085116395318100219582785714646225249252560995565061976917366191236017482164921891089176786409480515308216157228241699123626058294360011526093334508125875642092346790266575180381040306009100222411913155121841003582534943167706746792610828968378001766706180262870299457920699163462268773624074447885908396081588728259709584930308527247737424158188977264945956915096251553210577991754768014431398974564619244830980862704391547862240808493757652748384399481739131260690716970145394356633796899862701712911650841091915529685816309934023674197531542268917833220222260746555354152039819403267099602050636364546637240158175069214782245045266807498627610592325775346565249695654562121568372826155857179699207393085448352062388744314468529070561350850043124251380074647440466123408784210663727951215603322077321277281811194466302883757145521789710311994237205603804218982868541881175375094286432998274277872531225306823162571479556434637541983091187652047294318770394963453621475480011032787256547830582796223220535753762458076836221949380917439982089135550696602709331398429188522644048377501980937220868052523439253632499160138285927794866505325253299087632722029399212186942900498589092820835483622565269322776294315975221935444066522229407164240901125312053075243338252126825250921047007089148882649145332147285951650864650298787343460445811092677454470610405074542397354954870417390521295369605543814890410230813444027791089808350400100657032062116451132356420325363732666938027082148670669255922179000121311412983904753081138195437118641110668599135629021001163180840222901289842020856966369032153161615203464474443402846729341143782048693373257111708907500506085782887140382423253383371102792332074375133835339768958886406320011284745431210379667758509075787185754162570981390088122410686363175355456710041780735339288585994619200588619537659767724124934636789845321906381173026199010722685275213205688252101557520754968388752463378766311501250790173184390880400444350269711056055438962834489290148485228423089909339214980589599181906003003183916424743839240596428397303615179009361428263963831602078122852421598739803633689597044795814408100064597545263721862497469761409023236846115528903458487955449797785210296332338961528515746028410277632031510378446535417708382399122304151767443126600453046499323618425226819524456071471310431102099436875383795760089054127065109625595614186164437936268802595733055691027388649844150136725206019815074753302746052307884998580601439761954915299018624754257346153251160540444602917490340714502285313362322879946046489526319636343292981244091059094627749772355435013234976691353181684826825297550)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [289791500822561956476607493682885172788,38944762046103104066176506045406935,149533597429,337644439194159096572332202881644895990,311059879228909325849004238567654432533,27720770237037659340593106608503908120601485656431923318756685567741763436,227087555755013347501660844668222527571872790101552241585158716145621813796855,1022711431478888245969980363028822210827963916947708067225599754257194083620076765295644090367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10947181669247180851214290961025211810773061983743751576769714218313096748235334601582718422097144604389798506871782908467988715975218519249165254045054083974338707420851319519516034314888660290996027109388509959844833473012832465456700730018173678021668923238202489708208193806793362285199467270086760310742500777541935784030960648140670346952696991788399224866815274941429087321670509224247649816818435460287273231100066922246837219774685582901666482278346224484718041246841024708239111483555053039318104676660473489023344759951874701755031329456511817117449989048030272942609799582346350595983877711483845637585618549228415494113175860635967419723114728164532139581554502900152686556846304102157766059963920828588942788343583865094644556042166622071165648432981919392380170419686426514281151324948400712084364063317102479071504526549985130930082718411146625690962439403754344345269675396443489208854729199548213780184059992421280165924761520594704428210420448211945825949859013820975652549012770116017071898769771841973336599508589204658448313534568336542912641801634305840243806592659573362999804349963189117643443239976987479504742652612395599930995965241545947682689981163512164933191760056196413149918486614971854426052929221223008479220435415285425081469385418496249068886971286365540686915082530472224775336385212708414474390487756259020534677125953344944666920285515797619582972811142725401387605866250168049974337226897947913553695749980298620795543024163853211374385995444928114110698692957297720853582093019550918139439353254638287079040090377041450356688062920720389266484210296147132358587597073848268698482412578217223843694389249707671021836264124578550872463915729176542271383120869457382246291491140897000287497559896257592137673977084800463813715928122912264978918521144449504586123504232766827669086528196997197780984645672654814469073498749496495381529690900436694396265230823130102765105674761387472637509896309164103650610275991536434270343162584483663410500574941302754792253691540259759217154363156705911496781693403568461625198451114516643637601044245939415087926968487037039673697158813526589523291081105313008419355827154710865812605528243898250630318892453878161982970994587435672848524826551802495310583338901792467480020686952362736784236728155093040252942032101279752378908949604170076590295292103685013531672185491107529435505413284775798365807594645238984517674797801523487502021979579253873952561873228134661329557678832588045674141601474737176291197952819948943024925224436388625093527908673960978048734724869110228598892400149117450745152773536431526542952272110764874220117018110284661110936347700949873213898614022767112929199818833324780665240969892960597458757665246880309496832100967840322374217286169770003473471616324899207754218419733694472555610116614663368986842559908779399882363143462285)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29857420382214482455262158650777647,27720648895875652771198833577663882760238377697943388865375806645707317325,34887794776707811614253449079103593,27720648895876657156528330491052608131725393394216637690355508470056329437,27720648895875652771198833577663882760238377697903494313328523882942013711,25962752089563983807211123655057681,1436882652777240755006518861403308739207581226020249877,4912455596463820795857493041433,244587769029903480873579303445681709340,233954431920667086385933130382164009249,45191130075743243011988127459418403,10794834846150292915297038981410370641638039847,40242836246231324181125711494947113,41945152189828673927506035142107436,416363076617914997764791393537212502624982666956253239169484693809,2693952182760441666778899554614,40242687689799242288995239051305273,4199313873395037688543783952700,44542092968426389558421815418265918,30506011848043777671793419247853892,233954513109726621992815307437795221829,4476666848432088471460024295750,29856974723799453788243500499116359,253903155380969617994779963607809237320,265862475864968302991017218532130726218,249905249059177049409469909313231003980,5031294213457524220588436398413,3486193907448872446047302984014,10170294181257344014546427426978271518142341459,265862475865002157194043504385235362133,4199373112531194322840518402393,44461201043516497215909047388709214,44785719597174923942692203409285471,45110475893359959425771834543513953,45434994447018386152554990564090210,138793689443,139867365732,145238630758,145238761831,145239286120,43893055861109536104855503377113449,44217574414767962831638659397689709,142013210990,142014456175,143087673712,143087018353,144160366962,147384476019,147385393524,147386442101,147385000310,147386048887,147385917816,147387490681,147384344956,148457955709,148461101438,148458742143,148459790720,44866611522084816285204971438842242,149531959683,149531697540,149534318981,149533401479,150607012232,150606619017,150605439370,150606225803,150605963660,45515648629401669738771283479994767,45515886342906384077954304455582096,44217594224227918884573400583512465,44542112777886345611356556604088722,45191149885203199064922868645241235,45515668438861625791706024665817492,43893095480028267547037878207062421,44542132587345121000604190248214934,44866651141003547727387346268791191,45515688248320401180953658309943704,44461220852975272587126889360794009,19148456740462739700920832449978778,44217990394058842542234905365324187,156864157677295512735930502871948927388,44218069680258061298283212308619677,37192095212952838644126,34401264526974030852492955592597919,25963197756440607443559670334103968,40242836246231619887554211526123937,4001278525810229389858139906466,4021087984585618641889830478243,37159692081219635016118158491754916,309729758638744421663963269552419742117,4555910727129671834804542808486,3169281252668908119266956419495,3169281252668872081673844433320,4437086614293784211702045221289,4437010451524426632295009493418,4437086614293820249297304691115,30830500683885788332523516058837420,3486193907448908483642562453933,3723878398533908730527935635886,3723878398533872701730916671919,3723878398533908756916214702512,5070913132336810622118589899185,5070913132336882697304813871538,5070913132336882697309108838835,4952064843050818288247934427572,3723869935610413541557664489909,3763492480381300689683561193910,3723878398533908756920510718391,3486156430305742534773857853880,3486193907448908483642564026809,3486193907448908474844321948090,3644650234838872628229737816507,3486193907448908483640414970300,4753961791930654664802058641853,4753999269073784576075503772094,4516285764802221305012859183551,4516285765982939033117443498432,4516285765982939033116906627521,4912455596463784758257938604482,3941850147122770305940413686211,3307908780684068547398021358020,3307889435804919377075756278213,4991683760158784831759117459910,4991683760158820860556136423879,5031297842006212819711761981896,4991675297235325671585865277897,4991683760158820886948710457802,4516285765982812925730270486987,4516285765982939033117445464524,4575694797429831507103957066189,4516266421989107470946063884750,3288099321908733349558586057167,4555885338949590164649665765840,4555904681762703998716461064657,4555904683533645479585176232402,4753999269073820613670764814803,4753999269073820613668615758292,4199315081582879438439014736341,4199373110022220940639400632790,4199373111202938668743985865175,4912455596463820795851050590680,4912437462133768681051288773081,4120135278462438794664872518106,4971874301383395579727426822619,4734189810298395324043813134812,4595504256057592763350442844637,4437086614293820240499064185310,4437086614293820249297305215455,4437086614293820249295157207520,3169281252668908119269104427489,3644650234838908665829293302242,3644650234838908665829292253667,3307908780684086572791647117796,3307908780684086572792722694629,4555904683533591429792578019814,4555904683533645479586786845159,4555904683533645479586788680168,3248480404358026903089244676585,4496476307207549781085215990250,4476666848432160529054062223851,4476666848432160535651939328492,3486192702064917763363886342637,34400878289681773813847194585014766,3486193907448908468247252181487,281816538684205374286563181400411251184,34401432955729768767786889899155953,29856974723800339592255804840255986,36348613544294680262278551577207283,29856974723799454148540266781778420,34400789156790314666822143133884917,29856974723800339267996631669580278,305742966938750860027394045238614335991,25962722379003041012127721604522488,4555904684271605314527447884281,40242836246231324739633639013786106,4199373111055364716153771663867,220668399459958907385740074008964407804,41216391921713714539212265485672957,34401264525766285732600836907082238,26936277996459205673996728802877951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1188032822325185115939215673972504754492260815960281165461430708980127552066137952245587066650752355192790244984814369659100973547828924447645387526797195807188996091513550452065907514339924682149764315044509683754494521616635833828382133517330572433513469517088777473246350934468600361273383576977489379388938361835623958062670893302736607586899379435487011067555238044489291290540829571162390989778711357448573681546004458302452140342727684588987721205055174490289827040920486708384152853901954240470248181337320939679574052837496454983118128571160329354271245483108015305998873874238890117778029201422256531781937781802960813261343591069574194390339652972694381985483043339654678778155749126202527244468905177352693532800784998664010973957750057046375035676514867542778385505109160689123181821646859201259148867639599582221422204586287411084190906833813455551720982748983565378311337998435393122068720080173897354189587428607370677490379341226590546599214538890403122544306749023572994690276702783603695914367758167095321465632531061617465219577378963735506083709190414700175602582481503251754879736881034531737043895206772320822326431736919364554616916465719304731202390644615377292808654878485091157961993793008946870392419878056439970455230053201752017830898140082957300911615631680481262709268220889057139322971859019963525007537730999307013712172261111191523443834814234336696235437240646058673332443099705223875428266831816667939919543056098721640757104923248184735862551796279265440827930597858992220649232743100792866215263536442754829950831979885620469501933202132089109220257181701074171600932304734929951992430658573637445861126709116877608956430625248017582450324771839869472372156625041902956179088364113100340375327256211363780602759606057521934662482905551568169966672259063558886674443470932757789951389361494519562043870527534779792623619690804913318165378890675907019661180160089613851768280840507304266161170331468408795979981324481037907711420569846652892031838708721010540171689046609712001266009720325639031965368497527123546574671022590425660600490977356150687241556782710817112932039664847165601421528199981462182878856892980947672011368897601529225682238413882586734581815931821920058191489299003821929933847755146063713772922457995966264478429769347479720287798619773191172849480296714892929396233394038904093441877944523859315828702121554666940124124469157395483169269652749131917200539354920934804764839104765599321915407430663008566540136217751709842764465120251936158869490681446980193102378009895753793295040520761632092350631745393718831482698107120358568746014458375159382745980440587496009932105517832791844053431552921085601607836442008076176422323059710301836295919067254956405969666355956285011817287527177056637374652979580221314520222562985185870049387520256874658444383457218839842898606959244848324940209394637797198710305156060026007702469403259327885484362116481867155094671860881532219145548089371475178281735198716288256590032778278101333230014989675220232239677951531264234000258562188052155800294390910157488115061764544768029326482010210966607419881616923366653235569819420146875140525595711003698035635429825045288837569290467895871890479803500150615006259965914081130668442251404504126829799392006955251651517729778095979629958003652376171656283923923360709913423901817751553847098562858567957174183052708510389810153912431756117975621501102971364706643111028276187606808862470594998846166407747534068772156958303460562413774334952595249624305261202604814824620894652159113484594844281857242891791386139883778515959978467951338068475770160704500988766904503420455624077)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011848043778176238358955205120,244597423595527730984550854076963234305,40891843652658051479112226904384002,40891873368057206489992163032310275,40891873368057206489992155247583748,28558900523671823896985485186179589,30506001937269170889557269914821126,28558890615315806443588754417820168,10170375857001016433112958637201111468789572105,10794834846150292915297038981410300264572363274,181245115454917082018488752111769658049384592712203,157130338340917974085266258838436898182709917426188,175400714450346771851381695739424308123924785668621,265862475865004575045682733644121645583,30506011848043777960030395153752595,35374939035030261663501614721933851,29856826167367962083711648692478496,1484759992229295328477018051158059450253077572833780258,3486306342124979222029353886245,285803330275256584802972368094839120426,3308021213146746178520291156523,36347989610424589072672802137449004,343615741612568160409747186292697932334,29856974738307892383680701829521968,359572481838628352907392330193072398899,108679582387246384565439311781967595399858722047480149096112695,364226159017851684748678645383053287993,265862395022569459364706811967606891068,281815159004983350887388327426060100158,37321812696675042520708286523023936,36997244631460116396829827500614209,37321812696675042628810070742704707,11770942771933746296432997688884831961569813430539111539272,2308634438761130556122412227288299329331792,29856974733472188510733840984482385,38944762046103104066194100110500434,212690516020836410021178806148493484627,36348613544293942248382821322203733,38944762012252443301271329315496534,2983763960869636727382828469297625650799193,40242836246231324721562065900446300,25962752094399687247816819124773470,28558900526089675608276736693772896,364228999129663235844817212244012671586,416363076421755568533957488977645265887514107243790423416812184165,253903155390880393487528392235268416102,25962752094399687139712835882328680,10170294183915800006116259172785885638703030894,38944762046106646003185838929748592,28558900489820129916229604101595764,265862475865002155865607695309296116345,4516285765982921018718397145724,32453885830526723783090145503748734,41216391921715633288841700593541760,37322139533397595678552304642302595,34401432944849288871359028661461637,37159860451945310204367207345005191,367547281658272473051472750623171650185,366885183194205914126007423695959204491,10259508055075054223774977960131115539600351885,34401264526974473646414915732415118,38944732330706457938591391767601807,36997581374121130480728698708566672,372204042546194121397460360335843205778,32453905642403350847595833979314835,253903155390880391863926667978708066964,4991680133381362016668612305561,265862476172013705378482625205320032922,285800814810803691075644055784470815389,34401264547527393225536329593561758,760351718247268165943884143597198641797395445489181345,36997412994932236667391094057837219,29856974723800339790418585684845221,40891873368057206490011954241610407,37321971167507623768772758745555624,5934523216631897545211412101720762143260371225060806599337,13462805794583781433799638693745989149105014194061873619627,7401255795384811548150176233810883625796603255501647582422976984359597,30506011845625926573037906215740081,36348613544294680244259755021214386,28558900518836120564490371102417588,724429103592755476988986430862890449126341047141114550,4555925234239507208155616027320,41216391921713714629284258033083065,41216391921714895220887385137390267,5934523215901101945365203602719188686198484578069524357820,212690516020836418285482280756957946557,29856974723800339772406387004842686,281815158925738261787975545995378303682,27098388734991847698855393933861572,3248480404210543035688134419141,40242836246230734317731287641006791,28558900489821163060005120084583112,38944762012251852897356984680981193,25962128096456232452716146101068490,40242836246231324307301269463540427,3049094187148236516265884678856758157976268,30830520495764334128664042811564749,40891843652659379770786331343200974,40242806545342526317200218160276176,40242836260739172444787531461337809,40242806545342526317202417183531730,3723877189607836898926196957907,88431287059663199562113333663126607758584455471828,4437086614293658086717048529625,19148842992262549350840910433329883,364888825666702642486256757220022264541,244591987919657471765212080543328805600,43895105889814592694590736326828769,85507971509219776392542182685097958881253405598434,2337505251030925999026462630631,28558593474646053191757860645675753,265862476172049973448723401007897780970,3486192698523052831418128278252,28558890586300848794961913619981037,289791500574969112473386983034631889647,289791500535351403996074101564446778097,364226158998034972713555643951269651187,29856974723800339718360999164125940,4922284150389104346364528665335,615378959296248039395664634,36348613544294975266037752501412605,281815158995070158871328370235706614527,36997502145959058812132676432306944,36347989618887069809970807240139522,40891873363220765341772897511547651,110286520431518894177185045504494482933579164513816785898283784,372864761796469047827527525084565185290,29856905399158139304706844298584846,13462710013611808217151497037671869543427146709141792858896,36997502125406139395156257620665107,36348613544293647100473241506718484,265862394982954168886535065768265523989,36997502145959059028320866741265174,40242687689799242252957645939319576,30506011840789780536655439535547161,30506011845625926573000522282574618,34401264547528721391100839246734108,34400789156790462168706140703269662,34401353679210074144911539691103009,5715906953953554294455848865191881101574859230505790150402963722052390,29856974738307892383735677410911017,4199335634355046747838459716395,36348613544293647100473243922866990,3723877189608053087101741966128,372203474579310141894088338353777877810,9456572320287570972196649049058566634117636916,30830530399283615249872344632402741,1287211730306186514487164314473547623599994741242372919,36348613616830967308897254302589752,37322139546697403061859105378804538,265862475865004573717246933364547756860,271175493397689143943090824959410086718,34401432907372293315395946845315905,3723878398533908730527935537987,22068856289649154070303106226594631,25962752089563983933305310782464840,35375028196935940409237765856305996,1484759985806680734566151157740959291026104797602685775,32372647206235387304053464646656849,37808808427581106160151766300730194,3288119872614595078127415239511,40242836260739172552926703639765848,34401264547527393225527532158755673,4437086614293820233901189407580,180789044280397931634582743388680102750,40242836246230733993472114470331231,40891873363220765341737700790412129,25962752079892577412450068075029346,25962752096817538760938691644269412,36348583891762914624417102766187368,4555904683533627465186666750826,372864193641412137723679599581704332140,1679315083455960070339502953751011501062888915043197806,163707095806951563424863613256766459896982276580209,36997412994933269685059215350309746,4437082995780556760633517319028,212690516010925636152086164764332401525,37322020685109933053746711951352697,29856826167367962137818615895335804,30830520495764333570149508827227005,112696927497893860254288771165397183216651983477743355630822273,281815159004973679185611412434631172995,25962742176372263003291684005389188,353583896776796470836774495817057772422,6204293319849893417429793817512894948761965077322581779335,34401432944848993723449451261207432,265862476172014913714006429475520652170,413071665327238161520872871888523784543300488213842030038194693003,170161630516349590461506159492251132815,4912455596463262281318677259152,4199393671353677495840957211539,528324492566132183431488406,63606787785857039967130,4209230689088692711951000249244,162184233775764140360870569237741708190,30506011840789780320504644432995231,281815159173344404860799690075618583456,4437082995780556760637812777890,36348613544294680064089377620140965,271179956003212031039719917882912285608,271180037271499730046202059476307813289,281815159004974888111431000675795248042,29857420400348812579478538015908779,28558900526089675608296528709919661,40242836246231324739686423089128366,40242836255903469238423998906770351,233962301564954213651187057966533354416,38944762012252443193167342312891313,1269244030291975666557491694302178089672386945078535092,30506011848043777960050183677715381,36348465030176330186136438178620343,3723877189607710771739761484728,137396854330707343444075411873551787808179012772795,364228999129653564438260295210615022525,40242806535669791036232736749167550,36348613544294975410161736666751936,4437086614293820249295156978626,28558890615315806281448172446294979,30506011848043778176238367545795524,36348613616830967290882855793107909,253903155390880393487528392241174225862,40891873363218994328232227413599178,4991683760158820860555331118028,3486192702655213573723934172109,3142353079578882588599792645624789783940044808060379603677013560044333899482506193,34400957517844730800042557158237138,281812644075325390720066467934923662293,34401264523347696187571032771797975,36997413005813749779671864846853081,4912455596463658604682418627546,289792230989302851790598324310127551451,40242687687381390667784777257952220,34401353679210074289035525202158557,2177923469780758495919401224712934495101920,204715715834702797636819731746839634913,271180036964461581656105927390750483427,1125538956478426860066823263979586331579035883639284709,34400759437766595860423767918650342,4199373110760162767775937897448,40242836246231324739686415571919850,4991680133381109799686920512492,13732644744760477662861209559583293774399115210816079602669,25962742190879372838667234101863406,271180036964461581656322212317681591280,329669314529129429085700331937922982897,271180767418438420582623331999615296498,3644646608061341673967591007219,5934544171277087389336879445195916705476480165948330451956,281815159173343196230200044816904397814,271180036964489387983389212711083320311,30506011840787713996911622384952312,10691910169163352806344408622477431478374183553507003212794,265862394982954168886372903193915433979,4912451970867007538901256020990,265865153450082594406336821603917636607]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18866037268616178732981536496561829584373814816460717875601542283830495273068170093692869818727407499756049374237754576419029977136681336591636978394757554863534922272469507506092677166059456014710193234290785241726690152611110817065085021916235279356860489488090418024522869950801478568127561297334430881789977876058028836807409492783290473789893678424136292682107475702784557006129774924477068926203070126183188448498578472676660499945971195258996134098988540673037542168492088263743466902229147814252804636199898957157306318696690269327224184565652866655713639923670173742667246066796188776796932416632682789814670059110645815155357329274667963877712219501931574258945858389326283533481886755892041149316637668981801079127555326845467365576483761174451793919419484718859957104325241435378051194313873117534679207881428494393590827779968779408311833909718895821783517846454336704926922175659004119616901192266192182973172831975557007605373466561077903109093767392851043012936475632226433311758149044130638270128370632446061381877908551153152150815508603747373692320031254857446954811967005337036700384177206368295312027163935672008746668201180045171894937509715227018498739720500144009304153131490615375475393050848323498013134558274775047646364796008246588579145851393554905919517844723844686588635891728117184185209699771833671396422741030924735776143796858212353017548935375328020153786047270476629548980047100520884752289380650899484588318672698686433315473335079094258728132597871615716210326945284196121320500208911098857148461006781374331079683771892006417770922673120135717492942408416555098343041720049100361090901156086187351869722716433425265878360764642552008863642812266307992993800058614344591743371992144394536202231789577695932795388378250133447806967011084781898267978484078699841784855768619582613025423039302896741391166024208865947511658852800168127251078710341794135715042340973665854544377966492062178181027072565440117568965317278641245360069393051220643447821020891919980457492412014221020654376977550231850776064254966232702168759193836078372775979895000598517384738104739587515607171177527817590174672972852810809663246995662716672303428703850618718144603229096548627397761327984684710352247079008903603776552153739290689736855333247692533621668992295598983088387776235134605671532707824906526185369310961651502654168743357408839334794980911525808471589205844542557870610655501128182161014421739582773140848537223713812503924426021675939363113923665229658182969722451810130701127486070660703898626659272946528335022317087438319236258641507747665872999543878888314094786334021102816480684972125387857786452788050866103134014825735792702375638787025063020954265328904757146440605532573308067306229625196657815413773909534913308300117612042503237473517145702112510065797425066744936645263988395123001713826533779711335526476833468759064151631458008583926335419469190000030172230432615948285870232491451836128010101158216960756247498824201706670908565269966461926015643986811394621713831003529348096253031602849267216535129618407205982219011682068564758753803035902288242673953877837007087731947970192021819519794034558875343965467317676438820376897714441014087520116268849516875117179665261114564420390726111089065647416019542972674356949400659653306866568715321418131060476717437795943615823900757711301745956962470754459074636491872133924823643668421091455971055481274979311047306669635509207053780590046678156920009500898726668889948069281509049813800872038984096245729267377468425495558127552269505773657797454494081510941324025935693051663967453294302307215303958213406682644406377199872649375640348853287567384921214530930845906961532273700274877659786414861549354251322031191389947934373594537196565035308715260190276786225981554420162195595587361365825599962765891389891182615134222716457919401019638915534137653457668007534846616129306514467323250001817183251769478999668740121089794010007864181543328271004431610035708988974393029332763022155760254998451134557214099201736798)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [265865153450081387399248813215248294913,265862394705648344612942549387177370629,5934523216631897545202769847821143912822148911253030544390,265862475835275876673440246468148995081,33103002145452433817909320525554699,271180036974392908297564157524103144460,271180036954558061341822885191557489679,271179956003212031039557772898600756241,4912451970867007552095396340758,3486156430010504537808870351895,212690516010915964745421159140854604824,30506001937267399713869420776039449,4753995645838190659735691207706,34401264547527393171484336630309916,25962762000337853134059480454013981,3486193907448872446047034549279,36348465030176330186129841108853799,136649417768,36997581374121425610610668426503210,271182714549567408672370972777689916465,133426357298,4536115777825355249546074104883,32291636405231357677767748917240887,4199325962653197797241613722685,4199373111055454801342875608126,3644632100508784434046025901119,29856964834787578100638502636528704,4437086614293694133112160035905,25963197755239945819331059543712834,4437010451524300507314308260931,4437086614293658086721343988804,4912451969686361943163406820421,3169280050826692261144004305991,29856974723800339772404187175363656,4437082994599965161911707771977,29856964820280025507415978038273098,3723877189608053087104158901323,3723877189607836879129082045518,32453915507237153225034192329909327,30994037522091017821621812698260560,5437272044353652465894066201681,5427395123654208079483262870612,5397655544949697129464526447701,5556111869978225804651614348374,5516497788721093635854842373207,36348613544293942230364024766211160,5556114288125048972284382127194,5397713584015876623325587448924,3486193907448746321066601751645,4991680133381109799695511463006,3486193907448872443848012637279,10437984803371554735417746909729934941390218336,34401264547528721337057643718288481,29856905399158139304706844298486882,4516296646167723597784045888611,4199313872657059819408840696933,36348613544294975211994556972967014,2693952182761000181303219725416,4991683760158784763576779056233,4912447133983047440458673824874,3723877189607836898917606007915,29856905399158139809178172284904557,34401432944849288853340232105469038,28558900526089675536219141582103663,265862475855098636879760462186579240048,10259578839124853719101545651851771107510690929,265862475855098635551324661907005351026,265862476172011286936547585587996533876,28558900526089675374076349851149429,22124647882680307863585052748018757086106526838,88431287059662533812132132668969882940887028835447,19983776343622017019636671540078572498660533368,204986711719025758528222473478416549060865996465273,181245115454917081856219623747675640653334575490170,181245116238927652401969836634248923741556356686971,13266550584380662178397688712712924400904820987909940814972,760351718247338957970025179200175754913277249067787389,1643327064997196478836894500729042973174178612033201278,13756374457745210286200936656669192512990814880834511283328,154937015416500935859068806712253161830527730721921,87588128273402520507124119655136813270384987553759181552395397,64492231501395098444936,62721344070318981489801,26773830569670458164952863059584138,3644641772358171295239509681291,4199335635830786269336103494796,110286520431518895649034228607515610245922055599810004455629965,2047372673828326108799360798565742073095311,110282229396105580981819906546883600648368953301798487056819344,37159692092102476203906832300876945,212690516010896621932307325074059076754,44542112798440445962242664922522775,244588255807733968366131609368006141082,114098218142,29856964820280024984954437039989923,40242836246231619833440647257564325,25962128096456084878763556424656038,33103021952493062383989320865031336,3486192700884326138248160093355,108679582387248942639363106292808206479808244286160801813341363,271180036964489387983281088936362648758,37340191655671083148472,34401264581377316174745946485433531,112699796904246073734558489414136740426272603405323899681481916,40242836246231324613532849448199358,244591987919657472651088181227227227327,24130462662916104515560362516477443636002923712,43893184654028370315877685861262529,35569376273392911099074,13266646359506584293234476151115174969155659321626912728259,36997581365657911747542756737950918,30506011848043777960028198278014151,3179184781248341409571515671753,25962682755250377395092883033859277,36997412993723163165631924591142094,289786876145961771415217476801295688911,31436873228929464902865,2945625746589948840991686365456465864008914,25532906195880575083736,40891873368057206489985558176900313,40242806545342526425350395924063450,271179956122054274810954279288916681949,8632008733584817291020948266179414315251158416903778182367,2177945404801116451703865372547618703942880,36348583891762914426227926929810658,319035490681676629395759824617163302115,30846685513757909165284,33207904797183890269413,33208120860014841275623,37340263730857307120872,33208120983160143586537,33207904660844448425194,35569592367010187683051,37340479798086304638188,35569087902279271032045,35569088025424573342958,33207904783989750736111,30846577304221549962480,32322425044052719805683,34683608285487542412533,4595504256057592754539315242230,25532834120694351111415,25533122368662688867576,34979152441463406175483,36672854840491326939714692990805244,36672854840491326993900825030862077,29665913599521821664510,33798056470364287509759,2177940749988112413645503076523699211871490,2177940749988112413646683830274003208512771,265865153113343558693827989165887202564,319035490681676628510045789747369583878,329668097554835392830926574128340772104,265862394725460220944642957305797256458,38944732330706457668276424519820559,337644682622688421649203181259380598032,303084186616800300898057299273850660113,265861907927817856972708107699985327378,366885183194182940403309992635133437203,265862394725460220944642825349101004052,329669314529122175530332284175172347157,329668097554835391945482858590282294550,265862394725460219911625157221366113559,19148843016443869053687161038677272,10170375857000772697545489007246954660583023899,329669314529122172874001137560996914461,2548202530643225197354451471632005702722846,40242836246227044068126224663815455,319035490681676628509307166423131989281,303084186616814806974820963500683797795,2706085567765806937787731991388655788238116,766335836433808616186208505792775893294391925796250917,233954513109760473243821999560589944102,2177967334548028111962961260883252571907367,319034273459790959834652666715211146537,364889393693027086688404857446420030762,36997412994931203487450418257700139,319035490681695972651595413098894828844,303083537579692983010721373705619481901,40242806535670677110522600779949358,40242766921589124758391021220963632,34401264526974473574346326309709108,36348613616830967416990247798220085,34400759436557670040780546878186806,4437010450491282843585693623607,4516285767311230720409042429240,364890367080297991561821740133039842617,30830500683885788332490530710005050,4516285765540217175348414260540,289792230989302851790598335305243829565,30830500683885788332508126117274944,3169272794910591327533938550083,1643315738047225945515640153126960071086684966662808900,20874875131029300816727671326792837280591095109,30830530399284353119635293014467910,359572319579349105842389698361596421447,40242687687381390649757184340436297,329669314529122168299154502512848512331,11329720546860989221661848876446249963960149326,4912451969686127687807693792592,303082807244581361578370069700687799636,29856974723800044570458016686974293,36997413005813306805456352475456854,271177440786321753299694849295800608087,38944762046103104012139896580646232,4437082992238781898485578638681,903490681551636575711558846254257872230723631022912882939964007770,303082807244580152652856706443244053852,40242806535669791468611287131792733,271180036964486970131641859677476365662,271180036954583449817358817478283371871,2221512845718281976917255872349210439066976,32454083870705731396463146419365218,25962722369331634455210688206873955,13462805794583781433795650441534215368645070671339993015652,2177940749988112413645503184742046965015912,303082807254483672966833501668752598378,303082807254483672966833497270706087275,41216362206315444395499133776536941,38782482954979412107138570753353070,26045129580009821645659230850458991,138253991913213185178547718289151763826,28558870808275177769400370908374387,757360023860510168089579859809052980194415648904422772,291385510537071221578343797,17850580627670784019371763130017142,2337496788550026446072191755639,2337496787664582730534133278072,2337496788550134532463248647545,168164624139949414139414454985749538170,2337502833917084354158994761083,2387005926754846318955273495932,175400535984487510605502791084166538251583221245309,17850580620416196084015860346889598,2505848170378668872755913008511,20528027062451702244878707438757248,20527967641331439860103998721336705,2337496788402452493482515342722,19554421889920217617165332783932803,19148773691802555110586853605614980,21410000446362891865177235560117581748768449925,11083714219521195158409661097672291418471925804463238522249,319035490404370806155329124538576905610,88431287059663199562053905286800548102070016779659,19148773691795766096273781121721741,13658306728175888440451684103284810846951407529731690177934,40242836246231324793692236832843151,18256278336133659118347871094154641,120541455762,146231956214627402597357637595424204180,337644682622659405658518898293504320917,44866740315001141342709766756214168,688508681012107687256783789454078533125814532312769945,30506011848043777960028201499141531,159522126326467698709087526930568750494,1383004394292594372637494593432637696275082399397291424,30506011848044368562083334866085281,11419359170177009375143014542651196351712765348,319035490681676628510298094680595342757,2618967302579933246925636511798894069917097,281815159173344406336611280158658569643,150885228102207156482906656400770442669,204985953417470412298690804401400174058477997106613,1393964076459769102956566077935074203510199,170160007765086287672575442036093199801,1643327065666295073331153885651754327065492336977487292,34401264578959464535507890432222654,2297891170954439507351533888959,18256278336133068678422324312647105,1679244930395917617550144853392937194804968439681754565,36997412991305311526497230684726726,303083537579692983011009641465166538183,1487686276389514534842249716874403010519696007903159766,319035490404370806155455227527166535127,329669314529122171988557422022938437080,30506011848044368562052540487345625,364889393821759552590104682722883118555,22525108489674446121754769078469593962960758246,38944762012251409959220845788898792,28272802091830200608572237516802210341353831429301123251953264295882106361,3723877190198438969452727543290,34400957528726243840259128787346940,111694650957116006356741573428511924901310845115220704864347647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 67443749190941832059029844443566298944044006845854193057291325439556390223596242279009219906547650979861783539692346761827422045610682275252064866268314422089591600488860053711464358546228108163473773191078429957721347113792632210234866768222165525205375093711812100482462185915078082395127801833819399418118249032109256581921328548703571036751328409957765457480589690124146319406538209161830265177164609945526355844500365328032099758011113894585910032853233863169837019865786635806639955309505225460787048863366799312597000001645702272850527238727932205425907359237056099991865849051192841106438151955070467434610256738465076690510344863604594516142039974284659618673463849541985670745812043898645995471666440707185844578902471167719344061863905371653831903876561613692233412633602799026763456951353041750198562498225762552423801326487549243937581350048439328429084066513721374197543693561900391223128091121406071968712484235066955516805243599239319426538030271115186633428580764873931399196891437689003961298272685900066064628330694992500118892362949191792103703193555284159179059280974270635337480159763932958579556241673226449060864077397614829489604707248327242089745057343160600321286065388933476524035619349360354125723885611189179809580023238985380101310495641825032176123814854470917911694938566473439230190040478972094636922248751839098573623752015284227301945575877894455696475874269220693441492916324656134805827484828055735650093223681952644704462820176800046228434483479381433251202839230034001149008355125815956382984614496079867465575749375842437632135223569873008897616646981858230088053595379926111033380971670594103901266563891181216100686675195509120903553336556878073488843807328432421469673973770254429677275308940422292778502149721540804635399184713886892812841336795646297261947725692794238108989089797997944314720860366363004599884459820693939616668753467078288552236579321417838368775212261389026329102806433953464810210201120117258069422217865603828476670287223658761261337669613441707725588309246814267650697580486069991446120162643988711675104834150328851505433981519386481701174211966081321526507006588612619241722740901899779835241439725161823143836869030610137745344911027016965691469206144382575963688287645900755848368724656067523488190889466532423314974831942497967059981102028247590818542548230312707341995303204393759678428333476076623867260952551200390668156669962836517404959416301763008318137543570344508765607030979054279491303290675770639702664030018217425074945177817746543845865039162680220042924610265418713660600719282666317495879447072377886279574377393470341073697504063826723609310293933716500899311064475757676587163625363898780869482694849935287339610877494621439658476919354099199723390053599119179357621746380609493824552135884179904390244946187779779011719110284727940124909724216114940454171034451858617423184984729926682549658761778257863685505262271571107778583763216904189927698829287659811503104278373081105549315153471736869836796291365154170735308085822982787273676235394504666173109624247756646854932394947961906466731275401934882861365116947085013607292722620820158928989978615406370883911166815721327402296870497542611436336274071375460936662486372331480954244063113025380630409393484114443317266165288901851964456857607085091886001729609042661408389479471651318548273240743221396193388625604641821496496748534761936256408512968332914894252992906026851075661641733018176523741228225600804282818595826996896161190071198960007454107044047581547448574772108005502268578466283527282072143467200290670239817909959925824723961182557744256125809247455227123552669914324474832446607058478279956185523170964291391829462018234480904409911045887367726129757909317722314311378192952307072612583964271294791910077769500072343328087980137105547883234855848769493674699548732531594515218957710308190344456475370361402586344136031132833920449585199019455160783632982575759949975631358915636204691341016873877909062550372993721769415292433039418760256006363450896176822992137972936726149031369851989461970381815585907717732303768582840549733952216012679495862855326069042087574665997870139572659683864700976007855253906558243353115265701360962379909083198191531149323877610938889856261332231928131147451794549765099832306994532872497398088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [319035490681695972651577398700385347079,31074691792738284145316733158729228,434246398761868602131766176118214712778205069270229916536906080228731152606747,16308968922016738675794120237131292,2198832996892690588942999856678,18256278336133068786508715369539113,2297891166231496493352251139628,149555026204089692279617155246125065774,36997254528935653899748888864335407,14766861978683496995056808726373936,13266550590592356401937965939432652092065888973091171313202,2700651025271695100944164073113641032459827,30506001937267399659799836700091960,165507141634692943964033242982313993786,1393946130583682472150159805107421611402812,203533059726215383577941859745205918734008611087938,2983742023496489556683610820526993813644868,1089024547931304849530804881727475162719878,13463060201461188928253154198049436423700528230073794930339,227086120164842887881106832837364611706153927737684151930624002307017322636964,364228999129560476854984011798878463653,13462710013611495952268221746186056436558116823341902440103,227086119733454121722832181729663917471244958819044707709173605683869727696554,1484768762309636777781486467820033495605395628198241964,303082807254483672967139746443413792432,2548202528371565596674460310650366542325426,40242806535670381890522439967319731,168165516615469024645467097897320982197,2308634438761110740619302923901489200408246,285803573664171828623017455461854553783,303082807224773112024578889804405122744,46408252841306608067134711225609735357974847694524,200600065679593010927202167129755832017164993930941,1305108184033664815802946467946587360902774420002154174,1679326774710697276508292871095224298177278176800646847,12677904641985767573754985244145808973723666410349733127872,1377628529330326676726787055228661432886980,134472424053356134857178220094002069524555579827910,2003697564956704377543107698961644345927367,11240697265729331804156599170597656279598540489,319032975336047842452453855413989385931,26044713632156326664020482336892622,29938936276057447385418354583807696,10005052861550576072360632763586792032583479489544934532818,11062291304141086779410232167284300590778722004,1747827161026191124114523580505920534783703,39025822326019093788656047695177434,11230806851218951883174861195108452367393095406658886674142,28052081036439815795000867171960574940325317790515454055457990568984553240,1532670932392519310909258068213739769268692940090877721,12555640278159518194968642094876280832049114029958831384348,30506011848043778176200983613024029,4199383994044162475220502619949,49820989348373161945505365198895849228898118509159063845644080,1236055111683270488197654453512067244205874,28272802091830200608584210138215225098059755985713574927015951535937529658,1312262408946893165550257775783507915450231,2314074303036024007701053567077950998292349,721435216864196919264669766391084944089572290748589955,303082807254493344373696663476811442052,3379645445208662999340630301413051322734403836911662766012576008284353180876777351,20447055871897429745330648499758984,25962742190887637160160638316095379,329669314529122175530314269776662865812,19554233685554594352311047401711509,5796781854628800291057055425270658161319552609605446967527858810496920,1312278362522766205029849224712799660910491,47487223466561369478390227343802564073237520184009989521755579102368737184,36997502122987254053606150090893219,167502281821450166170953366964336699300,160189256095889888669286426878107297710,15239491513719954841772064480812872438340136210725139082148835101913235261573608613808,15239647180805297561565754267309195172765882224911587123514072349409603160950838503345,13462805794584272093750813947016186719743396006410446284723,126335341539640238089834803865099011613014763824634265954162026769590312001687704855226298,1312278362522657240918949899323797240653755,1312243798051051477638320682212213301815230,33103031854804450847416890883319743,1225160093117398553549735402282361922627523,1034939118196289687943507385153466074469481990894366585026744544822202465166210526855580198881,1377612575754334770817379888437508719618020,1393946129366539817063621869594233593767910,14632444570938140045835658726171331673441074558596428404085446015505012413655566297072,8044271479738731887136266585470157547193917549625456507542510812094213330387177168047231818377215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15805159885341223377389818257444271456005957720654016861162501495959594598768153039975647079055405647976259029218938095233392160484806255553982700495499249414035826762386963393886456823063047076947565785936147181588818909409622461024405493964084843551864987835047281747731147454726713031398140047367756422376973711258458706220560681784995228307731393881783708708917883279399818441967205910084882069015475809324277229640681889678211200898898506218230819940687849486331459002909381238037842129955580284752933465008762801494572365080352170896697094392378689640690500803967616286725587856299650950527977314399222449584404760519054722787953974416730797997174984889603454546781130938748892742656661094155854688917497715094011885334182079761674560176813872896481747292614959103893659701079056542389115132400520986915515696603996745280320218111025467174909310103680966884086464468336672749490888529957233804724409400273571397956909420312766525901461082419575088234401419355705123503724585798384497732261318493979634475966522943556333528521359304676941094012026884680669829967871743009395291384599827343742535611674006096545525881134491891433363109578098346021778584316377279633880481690957996411440415513787181983404067429476120348584321330243285215666018847271841130922322768008201733882538699176784534714389281336769303708245967414226372162551342451217644499986119033915224853270198585301083425531225590605785854039780178268031711866428798181439451981801901393759251183849809938065591098609856819111957846702989385256456066063860174352416931454664021280925156874207193359604632015934092185533781637016917416158866473682781481419193644174224441429157698249780121794500607601058077506829474394083068278994914171789089468811164508796323454861823143586266939131984292714472500356090636322233115791119891650102477266963850426125092937362080415989013812595279190768970730131479520457512205365320926931918194680215121124017580766876760217705931013412514131266662781329938118727403629476566557365964202826996236791819033478293364034713184804846965585281758728297714731254281968153206729297660403198690854378355929187430975413890664049508754562433319264639050458164318319227110763269966460335601983778303610889029921574174755821318334389702512423170006933585479600106457562753706649573787184108357386970257990929942359644633370998691034070827085953391479995287287258301285931664997365712558986402174558122920228951731402579903099797143838105084911104267366270681609562200716720055865282146642737947438447139230812349663509239087416116491567646026571838658219973347724425019856473768388320940974545439765587846227732835423548098249011067410069901205164425620757007326530182287252039735134836309065387016008752993275427385368080830065053662465892691873599093819789644848513540505038434103294885557612050684761084923788643373625731617303138776399521967063784938294185838916321236661947174687716691676545486569260425541359804485560876781247084439378784455126859601614951998001344475970993364622425584476412373973573426095008694187020116052064446790775464881835306219647584945085435443621633307266724732931340164535656589629932403731866053009155677925810690978886097261027387554067622675893858761537390140097845715814591188127394908148023422414391122)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15421794621538115001200537581188844191041261446030907415653487152113215268722885896402,1643325238120149813214323622807212038037158204097013976,2248360270018290800717692250332,1367943618670796315526235006406801682869324177172179182,5517603603723988350323603635365943565628530917486847699195,941986672533550431836393777442716497488126,9233602981922743530892355866779400481337354527,210880413323970906543575653856935893887529918354041386963703458851483828045898250917095768,110281812590240616138058299813334071296500913302383410148911470,2314074303035954681849928360645292072741262,69453588510943374105835697030286779538113012606017183462286178770314665619941140579490841600190425533,136926061714320151711214273861257832946,69453588510943374105850523845684248826478558973035367655599870264580985615299814875796906740883237366,319035247015451933343945585107155921399,281815158995067740429303232237825075704,245263174269982397153456799217038076411,64283750448890908419755688943178693851478048350802315932379647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2072673823682277937058491646583074663426340660834669163380286101121907082524157437305243208746938912224969145834326880517915013760471237546190718546379166871756913052786533758761341086972010359877916935710476976452126223063560244255963476388540704243559244255213449842278228836827783734367290179866420844904727190745336921872659409896807231041610891306910251810370293221700654679095136661400090390481069933970644408636819498812228032559590425734646786957446200790012913691116502911803647304181243030866531240188430208148589711262825987352637517680429698018650138684968882324180032123643907643531034335760177788794036978607293537577729235812699836943901416337856749174404197835216561058226105618543790854802123202330674926650661417699437445135685080879718071856241716138775445975653834129570383000421444597017852562462786659820341023570347387100213165196017633472357323191320611814615062560511609914035691206977344366312206056376704800502103036006119051859561458227198752659547412587751212484681292814692161310425988508723015176635099128962348080020204435164143077145825961795914235882644364316043695313802684975797659504586195155922881545268009108865298020528283570711418732551919511451759096907133447984172847220919680165190084455954075114801703634309662277167745147285675840182084654239726961336849484192211001696329354403052516276750908180923223012270175660385286975486496950776133506382898008246030659654811692327221032588860838952568149699953697737761616278416377167448818675401162552900079552738044525354485748307775151403171228419219838743681637742579017450383692971634040820971184221460599604303210351282653069756135616156567252038852657220042928291826109785467348234079742389501971215107376243891227182257376592507197785808703810819471224216532992924529076844483974053714674974323353884053475881846563812207065502130519505097344495131044044281203473805922239567375113361308758119935174827067984213592127656035229595995881969587742901459369809549914313977703085271808955202061976671757624598139023608221808009155750212874611873381191997190037431986021996783594043533321551132732243585243329787597843922282394083794335129989706412241043604370293810040740200975112564606794873575723890633459737409989037032993652302521724851023013697569544601360220533055267487534524393451391984099185923999101448029715765380803712601748290808094824715261771094365509632996005247519393536497105337196722941163977871053477415366627219126543616425647285030281218099237630867083078773135380890907512853427650887071703268507047845536597070423906707427371464426510422707485656893889653300070725417439085392774954697697332662540422660344880353228271460800884870245351588702782127815831914649316301100590218830803053619937624794723614007417957564855450672905639850074533816261611258188709769223930100190898321043519947774376138592944167152781300)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3142363031565749947874079958778632167283914154435007186432292102102706996589996617,381802659462452891816685703163642566241076884846734204939161676374,591068275459996464105012166339563883235501677072659980515905375161812789074748095005202266070486390729129522165295734,34401264523347548613618443095386748,41785318237135835921699078635453652893922820868319731750906560,29856974723800339790473561266236118,18956809556914932354425459292418501417097603801,673540708157214013079632609303976355895014729143921373,20527977544850868699415266693065438,591068275459996464105012166338568872497439804545064402375242777054513041404923919801616285887483337881685333425367803,434248275969471767872048566400677369544761894560930480261160176518094387784467,1165247794389572267480072564649413007813403,46606769980852931309274322062194451936825420436729763199560479,3054503475446332511607580072293350515518240,72151889096484156884247855618473371457464605437867440313005927162005995996380039102869400152533227580021538925349,1034939117892732830431926713262891103133778032770131554554344043310842171761856253525764451112,1225160093847763387821367844063146607749931,591068275496746196382079050203221907665864072462704493578737701934800078401485656394130998817461190510159863132302134,11770239292735098172728945991197003846673093949913727347519,33103031852386599208192030580419410,167499036239734082377448082870540708692,25962682755250377268998695906454397,11240670043142655615148938080450976320584166336,131243521708234492729734108959737308863522874310232164450688373055919164208630174805105452411292593149,1034939117892732830431926713262891103133816945251403906702476849505333192496889448761200323582,2177940749906982775230896394827910206729215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5739475312465944388468831851968016792501044479743535456427726861706603897533697541989123927096306252602346018336149593477105840883709102757310426436045445721939712698789867172803536598358893017150057799244215533861962953619026538760271540593647890141639183876361307533780438177867576318931884030981745645796261849615673300897565355296335284361873671667066056583940674793582063523611591569423097202398940761479386527313128782671494944836777500928299402293528167159021268321487088290907728686671856405575098053842092325856639224465397969861172938693399415565989864783672004604071940387575585904586807768135439468962878991908223096348798824460362225930346147925842280246260593555557425680455090743428959640271454095024873209539921826127010563479121920438455987541161867034933072318602558065791084368635983071598112706828278472404204654657500658224008162036930126372426558492164622202100630691334212260229189473187938699443572049259027775105494907256274577005057031286852501873522201666662129281584655844056996078084446677718615337052651991545834250131941449092128139411261269140495542930885867950152226300003112395932207328807943955147662393625632167988894323964865327934852560490716770059220622064445390848630080678592841876506964791658313535943723922531171832844276934665033569024955064621547283460530943387053126408979196611573559710277059831882306845996021397537441963841554978897719013399674073800399324825249985154588726611425961643744527065042640872727549438585090541733638386293169129297574984658722468086257061185375889844506432972314308947116603686777959621061560851731658967620194628989936524372501057840989113989451926322692219606989761913329885433468539408476318915885860780860755956259300598805090654345883683172941916905006778010005936928038831358259128921605021110270066103338057466192752998608462495923952452650085022934975835338250985418505943773573467105793495172312320773239619302147127529965981832381820896743043645355310867083708476609284094268853780632266249057566819884242013426317426416269856662416388025236037884236916863577532153644399644460411307392545373606291739710337301438105300484075783018847906908392800841004949872801032305608160146156509651599783161876122122181892015324708650847013560250243140753021823092160843852881627261690532932973800403498713233431402917577635015995633061420272458913034110920725279440892615083920470521170599178225870839290196700086795898647682568826540235527613723059680287973683864206111741711606884920428906156722268366992989019329102730835525751709269601750739252484969429053561447074650882064661376415860343200418624587710383249646464207263276085738778264163195286295843395581907413051431362433509981492074228756737731605471688002769858457695937455411793561461399081159910954318063621193157432582222329361620112069125144422341167756441217684383278185403521785277905387262278494564842783901120)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [34401264525765105032823350836505641,135573843372,11206245008523856228472698297823858834654186691216720637385,15421794621538115001200537581188844191041261446030907253285271599442738412953752677871,1377625206584697282745656124770646485478897,1154352777203310273735715086635880154148339,20121952922279871530287079330164213,1272175802041287133843803425321822392482149020641897975,1263250449591204028489665172058610135903737,4199393665450719392253900008955,59747663943399769294310542410107051855536138158760969973266962541078752766,253903155390880391863800549596955651583]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 70038044625309149817006923782652381316928557401049276278948203564382672028478399282299630032330657543868497183550716154906159762666684847966126240862438609603738514166546666031449289405223092004409339119157214479541291459494894690924718114644354964456679710374181237800131536279262577375810565082625267871837430048345364601849958865571367317097170165371253473594081527880540432799194369382616874632135289193428955917461931195883634101171533685852954675247146255898885677687185072564647335637983763032745232340268862907275100398431160669112745950722694180857952404663122782504646733011897593498147811945446535930930830167159953185499415363189913076734194279858711082421495245134821558636979752099786960198004160232683065484714087206661693372262324849263616783326361767440583218221514382394875417315026186817093460685820557689702094012487400391313897634192925433616917551672851358555117424988086265148989817030664613046645451931516708345099913008330017758424829311679562480204895451996333758736985192379309943557438974867826498564965344131920193608623470384767152068666879485535849020421105952277200492170650444833149592562433427736406968218611900964728369171229033920511667674267381104650601689048751874072081711954672263737521543419235200592382628998252824519945377994177378967612273023171508653935923652861294560438623696269613276001718677125456244430825464826424489770647885720393315749907384855337686435508049093775648215957135264073679935456258280272562894262411406264402003742028822202842873961412815829673760351811349226564981948046560658265340615750618461795113029268419526209515996143138081175990902225465583169290380439247271646018197887605186484511752736493081021526193327415440458884694564179156875704023679147480992654728982110912536083834199874593311740438001748674946418417133449281990207257832137841598393241964600403312091871019793710424841791256875755468941533265172258441060945445794366522965719543065926657301757378709520298398691332544512769876848205609272082092980456987189099152669814257466637691667042436699813781288981089302379240001989673382633196153872913726567596760485270126804684730912259225214972977043310713585837780220721623239296816169989211229125393649315580657929734505380010872605447455116447817029966183725156974917079227624752418968999342924970423296264849835523552822095368142444217938837025960546050672920116060515319461389190642446184717902754194477717508328766742883752828949645067862805139166662946760225768996882638292122956189360167436364880522055712021001204286426754100444505848408305716000809502723987263574999458152141159613808966587502653888073288811233673305009040424473090878798745351841465712318095815679758625426594490300290230049034958864670706474721477556820221982178137412975275419296936939295713286974427365484883845231378459501449493109116521384334928576182183821290981885165078004)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5437253912680417963442908179968,28640545140307069604022170619489797,159521964027565905987051476491411926537,28558900523675365833994817802087946,721425716434406665264669570079159141972286243328273981,34401264547526950503678560564981329,35421207493800379330132,69453588510936909207452598088432691630195197737081827217254067432256759705807724235263602035561442902,15421794621535464380120771518809202377036400182936917049717274279987568427311642553943,329669071140176703842412333810634567256,30830500683886526202271074499341914,227086119719974148389256861832330409927735144374790832730418992594998349901403,43568329291209595747317273659977308,30587775367369972208587614129761886,86237874556518522852129125224779532046080255045232,19797880099580583540143125543136884,20446570509929121463339782633434742,721433389942505204441425151389406861003667528508616430,6204263375506927920083743500337184641170949093554137968399,38182514079272366343782350050306608199788291367241429281126821449923034726217863136758210519291771177279860879283,88065822322107819723735584425411998933667589762999,17363644242920512623127253035298747,15361012116242298508007617612886913920134198864657231946005026408988049904921408483269,2562387610757255283641015542939171014559582701588248914226286699973523706489290134951874299778747441426518563241966284770,696978715322273219142139330845002152062950,69180182227385987793920789666170719242225001659726651792191577804784392451296512418848331274002214905,676065375891969092205014275384395110452413194381325599422301616265333900810254115387941886383177195948387814678835199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5309501887887332224133739771598977313416703095332261141549206399392469221413068844218399700014369544006496869528640413360963412446768912475716027108983146400429854164605171225333294552718510620843496405262563893691705436644521485981474024608777202733910006902178598788308820637787375983882013902011547499215776457417990282026121019693942505039883566444175643060785530357232433881841896569575706005215695337449919067351086069415890736314935535193515470460121589202604658942302516772901544639405167354723858114026814681096049297910973381895774380909967249703262973539565417791412896461330555624689275303051730579305852113502402251758193228263899287852356553998990479544762862097119668656751694444990562286441472033041732086896478680255766097180302246583626957581204724973660165095328657485597084347748013672212214337342670154312789444678791418894493525606914681224200188167662643693029228273090965972486893592535317684813382267134862096869707304330025340146326743621706751364772661879376948658692679649187355476984676746777669182725857916902382528635623311089989705482252711997750184924547695393129738408784981817197508535306211689271965762935271113502159325893640856249919086675176938164991325643993330625363247131979258988199632597287444362175074659767677797179447644826908405620058997182204400596073012241903562842751716145171600782753676741267538527745924485866985809136870211301018706772140876400535912146893867865033944288184938157910608188686043657739273757875701864488527633826182488480055823783638765455544974308155365432174510559284548523435523728831265560721181037843481970556001451301026874444148715609390484084246754377995295384534204817025899274311659230640550127785359303946506113670178033198698497237800674843528434607603013013422832870196043125211158053000565550114204602613341405398261819828353630542515629756800887274405743351581910106403171305842639587125786988904827355417061567965160327465807433890200707986152061858363796763791362348393576695208782278649848194279842969150076402655855882821830972285228912896248267111234071210977760962334953418703598934044579720581988131857845031349441754017215950858840002809658941579626524039963496524606700869989096506245450749938786777594489169095900778480236550763600198582047805340170337320412033017406129234728746523688747162121893696756016112903186444526084906582476603910094208622571544746890442870715620118111793534288208343201011429942858432869028827761852037241412635661331207315781208786610413753322762086692705567036800672660599486841501314539790096200223237043630321035347687536867475492565768946854509954025036785284048407991935740283031350311174864657371255062865443421489886866393498980639758075778964070819368757601206312629851072729425626887659252710705172418542268344740356625192367620774533474737873700445438908805384404498495304551841527375338835620625683223428879998918292517339007129834901628921421222747557217612171744028421244087012821823853622679955359038397669316527346)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [41216391921710319635653171937390690,136647979109,3486190284213278529707221987430,28640664045419411847888678006304897,69453588510931436769684096238701167319464455948034345665316716050883598485389182560719104853724475871,2308629781838557822278375221195153876627938,2416733410593332912086616519139,4437068485128946540528741954020,3763488853013203693685460873701,4199311454657918706149969080806,4912455596463820780448492335591,25963197755236404044468907309576680,3169277632975053034082530243049,40242836246230733380850596904022507,28558890620151509451813688401572332,38944732321035051381575368764404205,30830530399284352705286530546446830,3486190284213278512113425330671,38944732321035051363560970254922224,34888131550802225155689387042222578,168167545084268393155125295984755388915,10794834846150292915297037800674564365531329012,1053712003611427891970330598895226623591085397726835189,181246186805375583225279109841312682569018021032439,27720473600275161343119162808796864925689081916817899898617080895238156794,2060145019191591904061881332219,40242766921587500381939851376308732,1643327066156835229160486904088898699606060563583054333,7293416008715792183112024585360058130111889610585394612495426624532990,69453588510931436769684096238701167319464455948034345665316716050883679615027597167400800642729619967]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 112983171064808233998106372744485333669141949496967934019757725800854965282002197446131400187972515240381249216052952513005779611365250556582737185663078356781772590302756762680137278805645889722574158681086165689093721054051725443919051700340282107109665440006028113812845324647495005135704399754232208031706267314538316937649754115371458285634855398984244334632172123241546827362401057240726664126064429371971148704457242736850104551649914148481804738519856973836204630101965409940330844456942194285523587190163622595647565009465544063328784412170898723079713891671709024715268346242489126951316532874410074798203358452048585817238327065255895673033121929734852692201751752414613773630237797525144700065716406829650793051895847950095329387131575251946982977656647415186796917050781531532453552794779683531960537781294334836870476676242030500860983466286688711743392107075426871136049219843893563692018230939884748609071825262699766444369448898461823881919285626122198664748444959681472244871814850703898550474119060526870414948861722056153567472364464500418475472524698363042899517308194179140331794855735891725672372018933803076952130208516305948358674034764444656133930282021018696149965606865737377932580403433294408293710036821979385179070422444412359205959469768462489780146291009057682862093544645303466367785815076603836511398158724630927534795972473431456745503533053493455100711345170099425024462451118091080262683614243138847210232437146760211299963739925144148656106174430638634468867845679232426004994097984700350331845943027794519273682200599630999723223051365366318974605026661167632344485650538372205584191273207215764209294074991598365293985854628072984856426955640957034563785818729296953942382180270322749379897784203678349063621632009829263888221258265329693670336726461148603598890117265451962490992494285205314768278535191560744197309937400743825218799580631059998293786638983560275631223966135364406877599995326670977259425085842149368459330089542529268943016863872223899916826472289130821688511687171614212061121936064656119997245935344406647219649663339313684276103493251408542257903367253869971928672727895720210591671013774768031110709589624273149889895159300246037095624835974756961200696831364977205834192715884392047493419548364756932493084126050546415014086867908836350700889953240314831526936595802263809223144157698158714234254839722269180165851296780810785974180801905487357955398612173625209775926917483229840837112387034155361379592222894844106658671195883561779735491304290166744106545681392462429020257667763315828470097342106651573622097323618957471157662248904466840962819163949798405406307597542461676545207825327699504490736501374608620266914258223235130605685148558460036218852643967665560877907564608983769280034921580941145946077161091839461354819245348846672659379477468460856620006407470707465815314701211043784829763493563424880106929190564247404955281899752063675151175009407719792715370220482424765378611629102195232262924906978939963522096650912316)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3486192702064917745769821254146,11419359161535729140109969975728502133705290244,140912772126152476445967750501308445191,271179956122050645967460099145922785801,271179956122053063819099328404272198156,25962742186043669560208717403042322,3763488853012987520906568315412,271180767438244250514482370692709626389,18956809556914932562407850881928941622910366232,2297891165050778758643886174747,5689302972889734650008992895729765479677035371202129539627,13266502688049003564606722262290760831247995960821189030458,83086567264701361609020360454845116990,18823977806930199186341026475291199,364888988044835015278616128166884979264,4516285765835347066117178307137,19473411045387626820619936936374851,202061255046598114444108502867928004715675845767751,271177440786321753299694869087009911368,2505862676750634485357627421258,9817805478955536696142098290225741,3486193907448908474843516645976,4040897443360881755720910549594,1137487099211262991619707323668681674467907830341546599,409779250558822426930465794279109891296162864961947983560552591980,25962742118342347886217193354474094,212690516020836410021160787351937495663,2983762630748937618919482424037314317103742,1643320122552094376099902903026013479918860896867824256,34401264523347696187571032771703427,271180767448148981820602349378037625477,244591987919657472651088181234744341126,25963197756447100751516811624723085,34400779250852296318503275804766863,40891873363218994328232226607903376,3486156430305616409793156625050,27098557114183398131561183423443613,34401432941222658986463332766331553,22124647882680956930410182475853566505924342435,34401432955729621229871894677828260,3308016382313696416625391481514,2177973983284185192088931905767614252430008,3723877190198438901274415641273,168166895938199380744525814365227365053,40891873363220765341770686139249342,38944613459446990122823533520859840,37930847710032398234305,35374374528327423139978554136736451,1075202163688607705837287208366167127535247297634934900014576040659589810917645058724431306554401003516618,4199393669582826097960979575501,28485177951590149632721,33208120983173028491986,2373951369351664029293851857590384727798483,35569592367023072588500,329668746621660527871495769567804371673,30505942512518736718875538816250587,3169277632975053031883506987741,25962603507745049926866827702448863,13756949157457746607628506504663900384398921009272707461863,30114510195243801850275740663653543338351061504743703573323453760066636746660789203693,3486192698522926706437427049210,34400779250852296318503267751670523,2109692846564936687389403362044,34978143527394735665917,40891804018024021603054517433774846,38944613459447137696776123197272831,36750328120520745792256,319034273459787332318729569348214174465,33208120787447073846018,30506001937267399695828636403512067,4199313872509557935408318427908,59179569208166747583237,1034939117892554950262369159440713633886940120876347208996366203589468830757052740697547977478,265862475835275876230610102189967291143,180789044280397931634582747786726617864,32454242323406195967356131177149193,32453915507237153225007773449204490,32453905606135280876879846985708299,32453905606135280750779057419334412,32453846182594953243587034772681485,22068687848796336359231651895161614,244591987909753952336805178619580560143,22068687852419423874728468601385744,32453915510862602157996980765733649,32453598578867075655665925619200787,265862475855098636879760440165208175381,265862394982954168886372883371299189526,265862476172013705378392544385272656663,265862394982954168886535065734442660632,265862476172011286936457502569194337049,265862394705648344612942538359580406554,265865153450081387399248793392632050459,2177923469780758495919401062383229814190876,3307908781126934531351048041246,265863855068855204179034262163801256735,4991680133380983646120796533536,1366734840804053956537292051786639048028961,265862394982954168886012595401109549858,265863855385767855564563571357214323491,32453915510861569176366446142829348,3486192698522818611248129422117,40242836246231177039593454716760870,3486192702655213575921348293415,88431287059662532270391670373162778187470664741672,33103031852387927499872723498971945,181245116238927652401969836634248923521647051813675,154937015416500935859068806712253107574019967169324,204621648563708544540424405741253886809805369193262,54777974938122538708119171436690075126765834586183565129064628294775321393,33207904783974449820466,3486192702655213573721788035891,41216391921714895419078755432706869,2177967337063046902814440101578488660112183,1257898209957657029955302306616,4991683760158784831758849028921,281816538684193284142797183596667253562,36750328190889489969979,37930991930773590356797,13561139927403243520836139636070659909031656775301410173758,20528185500639449206411301445284671,33103002145452433817878504135177024,37930847780401142412097,121319355060043456867103959883122723962839407637314,2535534550886862549680078304067,2535534551182082530049950069572,2535534551181956405069248836422,2535534550148938741340634198855,20771099043281406206629219672896328,20771099032401516624012920167707465,2535534549853646707775576322890,20528185500641072772124357736117068,20771693258128516459573154268427085,20771099040863554567399961323483983,2535534551182082512451590009680,19554471383341354376920056386401105,2505882019121206667235688035154,2387020432536660297979678798675,20528185500639449206395906135012180,181245115454917081856229486164069370977974768743253,20771099036028294082850210622059351,2505882019121332768023375360856,383589237251704789511738607278476514403492486784223344316100157760781008089945,329668746621653270774803219640522224474,34401264526974473646414918148338524,40242687682542145344173349928547165,2466209906472713450907402613598,2466209906473001714268903158623,24978190467495476760430668757238696766329664352,13757335274498316333532272572567225364642449949403101377377,125340695066820666904153745401951333546862924794141966748435018958466201117372976143643511,6228816243851843943456050391402514908238593153195037012858,28558900526089675482175947128746875,289791906777763158809924283651164091260,1257825668947667377452688716670,244591987919667144500475038030181610374,1860289490868726250746261291340416867811414379936405237009330739754937599924482952,34400779250852296318503270167589770,141578360155182490362670888586872206219,27894738026043368125324,2228525418930208686095108518797,9808665949225319182732680076674106003133787120304533287822,20528185500640629870089612894516111,265862475835286758186372143544739050384,32453846206774059805589187406082961,265862476112590165051119548339342291858,265862475864986436286952663737428259732,29856974723799454148540271345185755,5877847628007054726560361844153031231596510604066169910487523149853660,1860250592736770647208901851199314892709290721343371208498465690005554382735258610,13618351593449259834992487045287397048488791333986471007431099109452165090125377185772912721212407,6018702594601075895960383799161381026684957761332357666340709324297582213620244796602013381895009723908469759]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 61275206053852689411641729563525389370773227650757300393714732281569331102355574132106225172656631455238072152674531731283694127263492800328885890956773803069156496042545405425501039697619686915119970874067941474706788584999000266000880707028198318033217364823094740486594882023463546528879410463882932330562580683378901389568476088334627127300608781115938797621527421116263258450105134329354188449356110113042244309477590362576062884999843690247342745879436977661707298855110370168298650662993389005987060651317777650426814549710938388929771083078145432118155198150748652036668564279639700861808267488273988821267415884397646454083652145192455417585372438743661295819283891637664648822945621954930619789068812695547886407376967480539827838331785866215156758367478138836241605236518763749710896820942842777276887834875744342075260377182868208709882135226438282081518702982984565472260165546283264445183650117057819827895711554687675019863197622168698088726652077319885474457793995809415941254288929113677053328175462673857823597079516897184910487296872325356675420007576125130878038665713317207326593703745643427396635760858851378597514241812165938915092222807180106697678217291645108119732772767665882294644411086914950392524561838284934351500196086971980088481726296447828462763555988527833951856802633877401121966401050077173594432695924728904185398237356407199158332202018071869924212667399611561551139552185895974207925549639255358269077046801680026608323065973923103070896544526421787065021434369912454528235391651583239869446370902948149698033526168564165489911843795757242659588278969941534419715821364460908495910890147090954798877346760932180064713163909148968702737329660324110713959387726516234888316204357924483352865407555029867153280402907354626312714839660017526876605801765779157992213505184531094345737302254500810680762545147130895568037132326452551213963376722789599380124791356045312594555950374545094166618652244698016238919432486999192192821551539675113728470149555299243353074494005760944523423518881398987314537701298144306151065388550590103368641039809721613160234949721451028272235170059200379834663477284037673089009335659074294110358212956746701688547765722173216723111178258602708496922043487062652672016949687693575995967661879285792053380377327428640729378533652836067738958401859925812529127794711787917004731110648479124617470131837267933578016392576695741923436465024247109232102998575345161692241740526796306376373636332023892856671040975440544885989717967548403603149967583435916901689324569185502834890289202182749174288982127384181333274275919621954943018627052036232458389740833455643927430159114314050494110726115328731031622240001640386966528262328026040564080601201596062872301772804756791581853030433765842458055946018259800665347425978313600932174895578860164201624146969677293935184573110937025825519712419272015701602278938107520203130738861312705102919987425896138390527542540396485556458412390576852463858596817586243797789546086172058904990245703204794815257832011795092504491410224248914747772456434475813023995753555215552849594982689325698146312239494491614882453077060288837549873393920016577912958112511994090740924208512028902923150880284790169969549664800829708193815844401184357731663522143344502222699636540710150141727919382344184840434566693004669476248425283997753080020945235856277888593586388351495320873710583685130532720515822975794722326414298011477693629933433411875575937024284553276942088382815993627064390255301354552623028332242029384520612210181748534040753062457254478059213011725379549209389808749452481892921646449654204253544463712941797777089128236620990202848075304328534657937289268200940106062751099095800084965955442174861812751990553058018038220900221)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15421794621532593226673975146703063643978541305191608407747920000506603808462712452481,751366040181198355249445651310438463997031452672374146,1267729189557170382425272464771,5070913132336810586925625685380,319035490404374432932769771508661335429,36750328256860187637126,36159744079785888429447,36159996281365021177224,36750328226073862059401,36159996351733765354890,1267729189261932405253372229003,114988526060193936983616956040517105036,10385792121615684064395337308681613,10385792121617012320047237503235470,41216243335055682440810580035614095,413068652465683404802341196886737935416797089748729770946830382480,364228836791055485127356282627592664465,40891804018024022179583439458121106,337644682533533763769576553964515210643,334985658604792935447676625533161551252,40891804034950016725899571167344021,14036685339096487350910137165002134,114988607486937961018789917805312062871,17769450995297411640469968065770904,19554154459810226911145476886214041,10385851542737865000632304926307738,40242687689799242036723277210695067,329668097495376792178730826418002441628,1257883698124860639201553135006,10304702097282629752852117535176095,114988526218650262012145631227605005728,40242766921584844050793250085778849,2386981745434548960166161266082,40242766921583958607024935469168035,1198443233426012505543415477668,334986226591489999765468490154216371621,19554154446509976463669960634906022,14036685310082267680159035093005735,1238076657496312551606000924072,329668097495405808612064971131521185193,40242687674078631228906051688052138,1355841817540826128760945240623721103340971,93546631938847002492059333717296017590804294514092,41216391873348564340362195088553389,10304662483201372620683320763200942,337644682454305604944805254065981863343,2228529045707235120633845757360,40891804009557999090925145349010865,10304107873974219282118315428328882,114988607486937960871179936418616686003,14036695228109691816591184771003828,319035490404367179230278131143936685493,1075202163688607704842519155703756187000934346968296919199773531125774711014440791874776057551200322696630,1312278362279337651528174765217810003637687,2386981746467566612900733367736,383589016368833770964098492309582488973875719674545053792955603896633519617465,9168609860909336283922893499905466,1238076657496294537207491442107,19554154446509976589788342387324348,337644682533547066676319193490296255933,329668097247779110258766661598231246270,19554154456181973442515734490625471,40891873363220322493805533695620544,329669314529113710393245820771149395394,289788985486840317511009574420474344900,112498021908509621564995763936722172561809734970092027166438854,19554154467063929420800240120346056,19554154446509976463623756718912969,1897362868589593922630913904723606178213655085429901330200668137180392883718043092,23594858167529844208449983543747379276386776534,19554154458600120463837352816129495,1366723537984544546620805988476423122826714,28558890586301144014940089031898588,28558890586299815615173006400206301,19554154458599824955626611087619550,28558900509164714169713907326301663,3735373219234330245173985246314336881243995388866855492285079318917595501886551526,40891873363220765341790477348550119,1426203646406453473859202201064,2060145019929479681378708108777,16876678292701649848690133898376682,16876708003263035527969830179812843,14036853649372919664987588599756268,1743213024402977350323561575917,2386957563523289040529119524334,16876698115462298999028109139260911,2060141394480546692171391579632,22124647872707852085668490796939702167270864369,16795825970994305611471315230275058,16795568477046363881545249728345587,16877015030530797631132329203742196,2050240292608198564244928083445,16795825970994305773653678373746166,2050240292608072463455361709559,1594632405096063985765904168440,16877015028112355696090513125422585,18912295194755999389008158804194611843404674554,16795548665170032181126303511492091,19554293098212818487381336563135996,1990816752280565271432715056637,18255911872029598272850107732342270,16795825970994305251183345040635391]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1326963385022069710587693189002371889621259471715938588564116123084033538053649577833778661152075311666697717908751522424472793305844053142742191573211883847960155498710520210107773908525829671650040045291260441384402686302075626307781048569658374737383808597196683709340566241047260770854898436789179232231938192015633716445834667611114174601216192585896816330559348082892472455496068645019747645591366340279778370570685845686797421688670941528622610508794243963796597909374772210645817774210083451070087949308807099827673369905724587183153377603844345086353590765198300820851533812286315843084323752647103250148038369618462394966265888355650400711619064589198900216672739219795272572759633743759491380331796159192529371848318270789171777466931505282799592729597421175110020841671747098528224083161896482097196736707157258246456867807914376834426269997942821486431144638763394363004336272717318358460603428016987347914649798887507816145654940009063014174144927899875180492642555682955330151024179264854243536484010507285208350006098263415427278761317783309306475343186957583426019488673662170866542245118144562734286949633526629515314431231005301223327859134822420348878957065356409931756488038525138683662540050045306417304265694991013176925017556547517189684209477081091330878303559284370371329008008544969943534180688669648680807554064470981106548521624635095960490763969815696317146369580230336836591626106981524498615286571280352688183802949554686100131893395482072813720892421990249086013492791065009922013303963367157531045730603183786309793598048174101267210356411518902709309551365461190067364872381514732513439861598782985502332895126240819161114289179390411475580527264295080706579591167488894691325001140356207827859382302208413091390790210429960342257414635486036912443507113070420660181238202770055631500659658643424106260563087247211681190432816916076119358927470397691938190896474090168688110931271821058893348582493963296095890525744365404367610537883141117928800932802571622793136063532655879497290887565557460754930698816020757118938932919493071030526558070726429162001928092888014931719655454188576815321161367426948151227860748484268886953922750032803235434845193495377618965792462519115617141396431870453885457105385304549616035191781269950164443777710370965619674895009039631792400442527142089689112567262876315554579175247743794402596996321432163397419488566642264989461182353303248814164580208214308383059212546270587523625207019311736151353437777930595264974091652462175953827436967166092621763053151003588529855479185531177603140851842284438289250920219187422602262348504664315508840846906964726060319358443479316923682747156857149909099082689998321333136351092799065631831678210342500840017543928792164778164377792455849685235269235643950075868568341022159448938641213330707819126156053487931610877266272259562778220878852049645002938207784607318243080455840804329904626755173262353050426615096877033928554326039857060903931096307610749180117296115327022176915062724762914952400261270690529881438707958152147401754154173499594204238864929499876630254571663252518228246706871172640864786241521508874192188945668426499495256895895707397568112940765478272283598769253249450376)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [138253991814171936815566651898286683648,1426200023318937977042495976961,694487683630489239259102912127227973856738329479362050,16876955606990470358136283273377283,1990840931387127273585348457988,16876678303583605610731488670135813,20771415959560454404189711766238726,15578683321950477664069903968122376,289791906153823240990007093419647284746,14199400225020072074659448826213903,16876698115458018921932099970151952,36997502142332281569483576286918162,1733325221746545752141097088531,303084186428627369263987295463271937556,1733325222779563420268831979029,1132576703213573999031270783698432634238486,751366040181198355249445651310438463997038049742140951,17769450954189063544805585582667288,244591987909763624186192000229035128346,2535592581244467261746941900317,166838317137970848033381946443233343010,128983095350493317943826121997978807315475684505127,11683628669897506306065318994523698,383598181914970231889157981763836293319038595291420456128566999015468296681026,12383833152841910195983280825074346313354072571174351124154,227088549795292488695125877687931122193622596209743074295683390600758104799052,7549614452527192630311187748505451943461664100449623022025004762642261,334986226611317596708823576791092049750,227088549795292478651714049233465790794242268034062948443817158387754554472282,15239654604169510884423886644901254529667520045891123579914364669140931482649689700280,334985658654310536870995398212954208185,46824831099713765299828664812843907590702691494847857734975513845234776001,140912772145980069256297256344932595675,124843250517356633165200479395031077107041074274689158101745406883839595590616646703757310,233961328643118538485085380458394433535]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 65439321924199052053668318713179228474649351489212528321677904119791196396785801109655075748159782426895134120285796972708552107730659610950104714798646232560524550803224170479015660526259246826696048818284100562145646444312111080207936760144107182501534306653367825887402749094219554646030219387022109079994871750407997784737816893522997472060629983000753553744092201809536517621308376256700682549717639649080290625955887004066549483763956926495914684800330007730751417388807411604031577239624174935364903886594824945793268851142223344975963848780046309399193955763479882599197073413141259504667085362448822014197725835436073613490305607399251122918171154242844476780829543929905508503072724229352355461374062506166030492315138385364862843153895023826931166619174985682701476970061038391789447130161514953463471355201005446694255026121441688678155874452857821218459677589561243566948551060110705008213328623250055095918749061415427804650090355333084632654360409136958082718550769624318305978730192170177250660208332948791535672778134494011558042965344898149681591843581735992816313647044844100382700983530352204832833384223924894481407693574671163607491197602554608093281222913889622653262153542796851049735823766774082626399968893384919893229095696431420257090774477514182909203267770978348000559906286649511065667423371450580890524773490945617313399801529139481797965851327102007506511829434998962608043765665174042228660674536989321330064998072997790428958017262694266278977039542848373222971932484309473591187008278900256306197574608172229800265005248986427719568644460379073745122594369913937191262329995904422236341982660838262044617376778138817797583776555294554557712112806312795642091666243719627092670223375931085525630040726914199760222249606926416475087188355084949597531679811846192549591879066178677106221387697204857773557249164825233994056326424559205003895485983751494233704025540606826463016869400419910856470554158546030822542806027762808285311939108592684065111713163632530513128376224496972696637550998832186680675108434808998812578385506250310268542135562515995612910268110587779139913704597034785218845873539752370015397807008588308819853281145269998163325267107766690640117324648344552715750795431949279319869957447589899196846959668039538037550953608811265807121694132978852410939967089318853075040489859941602367091307786755037537953103821037805823619015491397448209653945099291701069043127618753836566679920240703800832616444193860621400061943749290481014024587612046901591158112692757095937341869327577589577951439120100105618350793185451514928721458454390887306603087177652854652377320194310353455339555465608002444153442411271706769367512065832318538440094790588228474850510791207658219886422661966894572512251476941774616530352125805737974763165265137528364514934771227861948078345082170600306494800405062757876402580837769669969579374605951874284532303272416684136287893020623136967484469839146)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1882543291191607365284221646350464827585624347910487317977534227024852033279735990,2535592586705838500459817056439,2387036154918914060811007277240,20771574463039050188133225646897339,2535592585377168447026770852028,20771574467875787366965415567276221,2535592586705712322702557690046,2387020433717107794705136597184,20771574463039050170118827137415362,20771574467875638892292906859215043,20771574466665828205430090072963268,19554293119973778622510648705792197,2466267939044485913588917713094,19554540717655698586675468476987591,2387036154327915611930659240136,19554540746672131920820181995731145,2387028897231223062003377092810,20771574454573913101669821623941323,25828054105458511296716,14037101334110782242777370192263373,2535592586410618467291375450318,1225154774826340323530076837660871300233424,10750222442122471871276877640705351273182509268,33207904513509890308309,19554540746666966706270988730480855,154929923779517832531648426753653382721241898137818,1366712241574851034881663821143466886936796,19554580338991691264243139458218205,908428601441559380768615025889238246304030544741982873116790601953,1034939117892362270416185051342608564290477449027225681489457535342825608617445153167357622498,1075202163688607704842519155703753315847487550596190780461600238095068122986680391437881260405591363401955,2109658992509538397338682898660,24942610376724702673125,18255911872028565255181979997452519,22581427135289880066280,30845568350569387112682,14199400225018742864237818748090604,233954513109745966134130756790755309805,154930369843427780162522978261116411135952104831214,35569520300618982996212,1911588587403604474133458991435,18824324462786328815595410224691587,1312282348989610845448694322557170812467658,227088439178545736693825636316972899031130703843500702364376139752048569727435,2386967236848901985718141303245,15421794634203095509575307085080559409886033884218267567028211039246216189079778867665,160188282282728922737135710437791775186,724431661622034219642644503836021040956617997811300820,1393953442067944868701540258608757271542233,581529036347038422503897577,15421794634203095266932495267797851720800347346976541283665937952419140735369381788138,15421794634203095927454480425915476227224767733022543008403949588625089646185737730539,126335341643391758304012974092330922086830295783083647316910231713134440110306187783813612,175391615762639324969265767249801510363794133072367,1043087262648069956282370192175586436237084525581786868402943800964725018782889423539794459135]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1112020976714979251316618051804656202778347000398549314668227017157168896524780794609645775587057849525167473698740472535289324007175076684057003309872571787312177466721282825874136879867932885694599912294146109714846809324999450171999463730837339607537756138424256136894385490931645329704373564908923770207813887475042527532899956006698561543269963939411860681544935776110496904200842523415817664399575398402024247663323582071889229456038550557727108099521430431135098683332476740377078927359706137398915589092529516294822600161397235685743157842965863383654412788423659914286373948439295982540955627563558862639255789204506767048142668871786278548400230479204444473422355528488556485662830385191506045829013330112388510683626207642046034429741769918943703320615491310672091180913384717745013551407817488309457011252807328120422374083087975860736169005187707953037886021410058927226931810674207231398525666981412631817929155662550252892457688341776492657619119038099867243975020771665742288349249617360162285195825387407264370886498765812003786326678486698391787563078033964789567444498997062426685306620813267954916390993319350010587387864139097149714502494828777388497544045490511946547987532421371729330933341651141750606609741720743520168867068635917171420311047992078757894185793651966401426142594943120862055221026835166917180950968905995571475224391787997025599439164356292905469369557626015503598290962814578195685574201117116735608861424071274859877562091264190448645287387923525612768640685813125784369338224325154580698406528658703107828821572098751351017762366362728236772952486124222614429605895098801278801363313693742440464668193202045920635399062449453601377943588471019749084465386818474103422466857241585207282644210300716499795672179983969848090938762244800054524573597272356866400417286977238040231047752032609205217210320364087072803936025703592192962699735085249026761237154498877440680469780484452253009997427721982796051403694032932806393085988737266743549612148391986564350256657752468780370416576604118379400733785667467683366162616002321609743802475586964578812635185238334724020876566778961691076517777378001207097078939447105819253626516643948428719866590106741111588630020378725086031650805745642381778717468175146712558138369953088960523891254103069712816366035333950585363393758949415625227779641804977905878901289974951327343963701383767912304927072754737300967670516916655837576460716959585508153760037345643062255719630125386329473545975318443354421734666120471802167679218820792077485142766844548852110443292124174905338464529729949602183832420612230399319288787993338969703445795958623390583603709205509214784952749617432016521196194977123133579094065553526210601966844255743998635855761930146811135633680401155745669702522488509361887728837507593344210306084348028041434586931628288764207989262928746400941547526509426419586510442001744032563841746649945438370290527236041391214299843519576923004033440982252607719095314279282542500101364947793367354374982287384786460429269423720666368969802253045624443726600093205510396984752862678584995086797)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1882543290307995027701720613744854946386761150753972324636028160505279390045813435,24942754491912778529468,34401432883192596205320257680292545,2226962014507719148657318478627303370373828,1198462582880386551709876927173,126335341576695513026016872669823113973697847168614043365260910502993812127322691894098632,3644632099623214617723770682057,4199373111202884625542819265226,138253748662956897164265377849879935691,166836369353163573968717615886882159308,35374988534493517701136367617686221,24989711337899243128920736365394639,24989711405599679413222321402002128,1312283012954403304599228227607564976241363,398260517618657986441666743719398763784612927188784408998349224660,88065510035440491829056125582205048567851098159841,309061249843736175824296860688247798498,1350389320245119387620970065155448862522084,34400779250852148744550660891589349,36749823655775870499560,33208048793623636589289,36750111921336394300138,33207904513508816567022,4595504256056475595731928136432,35569628400205790034674,34388892651104552729332,34388856622307533765365,262359483833059698100779766,110282229396105580401907962617340446281629751338637519099640568,14199400235902617015631633554356988,16876678303581687059374786375858942,281815159004971260743586283215930374911,303084186616800300896886231428265261824,1713513346447682839760635181826,30845568346171340602115,36997412994930759648567999171508996,2387020429584964965630153964293,36997502122982531398723578429553414,281704658130170384090774279,2314074303035954635900563927894789307611913,15421794621538114650717939095303577323287514560710658275364512466435811534113022786314,281815158975264327168581900449314618124,5689302972889734541113318244438623702988690347403283905294,36997412993715193163220819190070032,6972804756407366298735789646738559805301940744539535700882311565084621448051962053687329688341450942109039377,14199400200840226471945235253967635,303084186616802709451366451935047170837,84775302581439352910020481180356034824207933651735,19554154448928417876144673471970073,2466267934911910791726265645850,2387020429880184928405155330845,303084186428627364541026205500344744735,110892162627347379685932815141520731055036284954654981503957792,18824324462785442254846409906436897,1366712239546451609727806831041043403225890,281816538179117375482170728862402067238,1034939117892414147081856582937205142294532913667792757090483534068115422159665172317351295987,148888221705976965809479565802021174261,1355834502648752423262018558216712030370807,23762162888793997196282,12282960395663125387918456667057861864107845536464421219941683380393791922500580235511921123638269,742387302775691883928482804565840016943683117242760191]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 11073909405903692804676271017046401907063026067706664267615429572650636246459779014114478038567466558066529388152444460353823412979440119199010127649838003235628985648079573821534318725908252468282257616808437135854484294803170395006305399210172628049359589386197647857568070871202755046499453735655090260250734397314621588791587755254202200541750726673236419787094725358777637116164333424993303001361876228994260416350103673777433494362126922854577061331060216880539942871023458711357790852856539673849667635430485589412549209157036045822949708489236935461006273334782407644858798895091641591959013898927392017474367791454116621448734850067698986921488362673740769881883129630768666330069592201383573410105437685653585190263614258504344639678890441838196513123107857557437685088011183123892915542593248470494692306046080432329263313745863577811598412964050165287316883559926038177050086710773612498667794322237328705193975987370772710123760594199390848692494193515704373514563041554871924476138350762091743308060133946086442418039494753422162253962037200241445209298497471987913512032107971086942679814617226966621631733571970691328313065824899149500203868538673007069460374135158243771672328500404153921331048174010213093250786006658149747115842778990770046287322675603097385375251808477624996403619242948096108417568668628050229386712085904259091598503978907612868269855596288348532129634723074169503843630529531305732995516642236911036585985352181970004271530525480050154784164658053056563998118099226445148848794982325268297507162414024690857668250933464742189538070645867740598206430997146421450798531999086236979674209327726754116091044964476506312042154171477372401554026401945041777426764566440556843032075902227844912199663222166815158155951912054074229591781569310439617187609800013049177119573063709747888528935222631265390047956887890687114699118542524242426155444818147200974015700084802573459853630272845707587578670526895356534838313325522987333417011719768353780725610193429846114656851876243312594960379810046518443119732387322018444253285227153523483128854029033045496280598079610103364430349596959565349881027833630580414183017176018252558948376318444199473728559823307897925242152436930261138754269088243091130145407944900648015539166650786560081650206681735415999454524507007641557418057228403058253632959854376358709035517672543817974857253301100417981477669239492552036201260608393661640132100281957191959154947996141906441319348019535514289025558366256100672483997192915467671766398837839295193560612568946389489992257183170748239469056190710932355739281141368969182059604141574499820766106434897717846239026064354321873559288438285259009265440355739295487987979375041952767002853602608875124290094532237122233147605300718018342898507054095237233672470335604592909904737113576185696673736784140451560874132897421038017511087672750871312071371943541521899119766838774372440196052797730817799662170924355758864068605036285810049616999357415571502640198371010857824625825302416140036343022252203142592693542776905497664096559402385857011177550250745582498536362549518598124475741955803438457444393858253195320482117635733581910545030327724126812416495629375170372)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1101545118410968912506891562999374306249228620583779376,15421794621533366249231347187417822216369702125605832728656155583470889718920343829919,353595255064838308462565493128835087810,126335341539601336313703196159326799596500599812962983043271915753199040896756595973799368,69453588596499878604852811495858749106277165276404965584734694713631621021858235063444343743265750527]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 64138522748180245575047940132460474216559088572676770450758581298084667026226031691227733522378165966903440594398628968218128671000000150899867751664281772125859506861886594366890238514945375053787877519750111590361501410121700661333706637187212116272227434209565716091773004446865542137260669060325594239577057027218416453052630189607652498623617311707801867177052863181042923574401427133775759007572250596845720042051523583891177099525474374792193365050362199884839039358739814465687135338020432563626443719819999847387751030447067783975569162086859557093944229126597447027479546463301539452239539907087312459161623110889091763341856456178560681563214370647783247777258191160873434787803092744093019790122786738357789638073293294644961704647132399454576200559319329979467119310896745864808438773315525816805944092452903897189466041228716508442521483338473951173631858373264290840788843565263209608992563406129781456508869308638440916770550723008121837239505047932980645999455528997049522037810491215332663860729332050238728324818752555796495718903639185426775388392898600570763660557850797159640845216503600702437008547134591087918141495249370541263607327377401308705887192281047620515167920367806165031046734951449086203584776182230492853321643598115288101739587985334017968915753231558534630061937886543882685614809806533286753820185110638573656024000771224693972171971500444824764877010395803516906664561940567547665288768921827099117040244987483515609089422995546876438478426545233950662165702797239497626543633621638143953223926720679086416452526380267275796470182534402529378173585720463701633687274770444253148955912272299677095330269771394357403355551681284427094512673823737327250196680461913931855891045356071841579220193692359963787798372861614484041766980453288794039394428306152714732222304550849696447523332468442231733929321296195852000787565496201346991289352428370212162792715317668894000375108311386081486207762653902830465981616035406060306385558666628894354558784359624534356147026205005392551970957088981490918448016981365951391515604631459111992671716032832255146758435950021554194232547581333398595378252237454141019909271785674095556083032948593227900812757329846094403334653685878850536154518367538717189932356789449582182321710328742644365588477079068696515023618438151220212178010907869919820012573558591212599325402880379230290351321914610548291164466525287656641771180643455820213256249889393049190478084692822041823883910034408825956582571839525622764231991473551250316771171451406967738353237274460357304169440571921905736011160482974388454340967089048763918002549969640606932328801158117923337555252599337934727941192230623011567901507319865698308783549568865628054079728068608497648564795491273206699895601511709781349222334330510194275358618190694159548464395930474520214173114454462685397534182312072233798809478514347842841176040698669249764542613502571072982157)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28052081000228269161514572527636158589924735932904309244811483136655474574]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 399 s23 15872 (Replay.Compact.unpack 399 15872 2625701424480951382991365802407887240785925647066537070228200433634801269948229515728431907911840823110343469682332945807306785278491006345040576331647818141891767151791614797936557349267331505481683002067310089078566617564742161927655612046066763877926788745656890083825396712917686765210906894758810171974741235237065319878197847246826813718679935170121170465375833956420767655844235546533989528576630480268239415249240121308251068530872962779009158781152133208442645655143896725707326578630940204139603083042218601343405178984936599857958322818154500248057334901879002118849952116916502684688919511921414470328428548621431323199481441529550061229964331715873224692759558077066554857645045038459275608781259205256159271686756871927584309623255735969868659697844346248246712469799063373391968707607672469148301459663093628707721790573395935438406105700618451454422290857149674664314286124762545507108771867531769637846967441461900743365847141536732007335500461312931732980433772856458799112235775833575288887003952940211448368812763450044666710012116330786276012556387878913814491897326235032644216810360751847306930695079651545643478748216900453403081715155993923543800387971275886200661371368530112455998689734894705637265111642824350759183924096523716577983094935384516047776275724223072156136163294446306216076620575340957815379572764714034157099394482486821403490102876175899981427265882710854045053222857730270465110220536699779677391985961307639544894932052606928978803671356003456467822174515426100802196511254505639042777912769601650532045231513538400436115643077040476026628332993059710124772537730929405735352011741643836389750858834716664874817594063506018990473334146249043350662393855748300420818056224536857465401025144437325551951788053959091004991998766543991326426576114886431484690223845175375388087441266651536809023388705016049093921152907999987773127734805808570091444455090072873753316701015846612424360159481523846362902042331742720656222246587278944289094310639868915290283876231186997636161824152394010964193174179546801146047744979516429657852178251943242007518276543832185978409544584431308108960321549429869333541750864671834162733394942197839112558512389593943880901669643437265583308109035840195225210559262300165025874927001638403256021534073246001306491633344394264502806903933987124861)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518502482588077706325956270574065132332885922139340808 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16270
  rw [show get s24 16270 = 32566525313674753300084518502482588077706325956270574065132332885922139340808 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518502482588077706325956270574065132332885922139340808)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518502482588077706325956270574065132332885922139340808 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518502482588077706325956270574065132332885922139340808 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=110 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
